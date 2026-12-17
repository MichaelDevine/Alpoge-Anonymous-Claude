import Proofs.NumberField.NumberFieldPolyFinrank11
import Proofs.Finset.FinsetLt
import Proofs.Polynomial.PolyLinearMapFinset
import Proofs.NumberField.NumberFieldPolyMatrix16
import Proofs.Polynomial.PolyFinsetCoeff6
import Proofs.NumberField.NumberFieldPolyComplexLe6
import Proofs.NumberField.NumberFieldPolyFinset3
import Proofs.Computability.ComputableFinsetSum5
import Proofs.NumberField.NumberFieldPolyFinrankLe18

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem poly_eq_lem_61 {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly_2 a).Monic ∧ (recurrenceCharPoly_2 a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold recurrenceCharPoly_2
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem alg_hom_lem_208 {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (polySumDef_9 k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly_2 a).map (algebraMap ℚ F) := by
  unfold polySumDef_9 recurrenceCharPoly_2
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem aux_lem_27061 {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : SatisfiesIntegerRecurrence a u)
    (R : Type*) [CommRing R] : sumDef_21 k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem aux_le_lem_331 {a b : ℕ} (h : a ≤ b) : auxDef_661 a ≤ auxDef_661 b := by
  unfold auxDef_661
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem eq_of_number_field_finrank_lem_4 {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ skolemPeriod_2 k = 1 := by
  obtain ⟨L, h_step_14704, h_step_44441, h_step_12634⟩ := aux_lem_27684 K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial h_step_14704 (h_step_44441.trans (aux_le_lem_331 hK))
  rw [skolemPeriod_2, hd, pow_mul, h_step_12634 ζ hζ, one_pow]

theorem number_field_poly_ne_zero_lem_2 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrenceInternal k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, ringHomComplexNormDef_2 (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      ringHomComplexNormDef_2 (auxDef_9006 k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, ringHomComplexNormDef_2 (auxDef_9006 k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = expPolySum_2 α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, h_step_30869⟩ := poly_eq_lem_61 a
  set f := recurrenceCharPoly_2 a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have h_step_2522 : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have aux_sym_8921 : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have h_step_42239 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨h_step_42239⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← h_step_30869, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have aux_sym_5060 : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact aux_sym_5060 ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have h_step_55495 : g.Splits := IsSplittingField.splits M f
  have h_step_10762 : g.natDegree = k := by rw [hg, natDegree_map, h_step_30869]
  have h_step_52672 : Multiset.card g.roots = k := by rw [← h_step_55495.natDegree_eq_card_roots, h_step_10762]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have aux_sym_8786 : (polySumDef_9 k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    alg_hom_lem_208 a M
  have aux_sym_398 : ∀ x : M, aeval x (polySumDef_9 k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← aux_sym_8786]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have aux_sym_5102 : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have aux_sym_8036 : ∀ s, α s ≠ 0 := fun s h => by
    have := aux_sym_5102 s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have h_step_12611 : ∀ s, ringHomComplexNormDef_2 (H + 1) (α s) := fun s =>
    aux_lem_21019 M k H _ (fun i => ha _) (α s) (by rw [aux_sym_398]; exact aux_sym_5102 s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← h_step_52672, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have h_step_40290 : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, h_step_46571, h_step_28935, hPc, hPe⟩ := aux_lem_14255 aux_lem_21613 M k H _ α
    μ (fun i : Fin k => u i) hinj aux_sym_8036 h_step_12611 hμ (fun i => hu0 i i.2)
  have h_step_43576 : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, h_step_40290 s]
    · exact (natDegree_lt_iff_degree_lt h).2 (h_step_28935 s)
  have h1 : sumDef_21 k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := aux_lem_27061 hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have aux_sym_4200 : ∀ m : ℕ, expPolySum_2 α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (h_step_43576 s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : sumDef_21 k (fun i => a (Fin.rev i)) (expPolySum_2 α P) := by
    intro m
    simp only [aux_sym_4200, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := aux_lem_19801 M k (fun i => a (Fin.rev i)) (α s) (μ s) (aux_sym_8036 s)
      (by rw [aux_sym_8786]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have aux_sym_3246 := aux_lem_26288.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have h_step_55153 : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h_step_23174 : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← h_step_55153, eval_map, eval₂_hom, hx, map_zero]
  have h_step_19519 : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have aux_sym_5060 : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [h_step_52672, h_step_10762]), h_step_55153]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [aux_sym_5060]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have h_step_41725 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (h_step_23174 _ (aux_sym_5102 s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, h_step_19519]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, aux_sym_8921, hστ, hinj, aux_sym_8036, h_step_12611, hμ,
    h_step_40290, h_step_41725, hD, h_step_46571, h_step_43576, hPc, fun m => congrFun aux_sym_3246 m⟩


theorem aux_lem_14782 {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : ringHomComplexNormDef_2 R x) : ringHomComplexNormDef_2 R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem eq_of_poly_ring_hom_lem_21 {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (expPolySum_2 α P m) = expPolySum_2 (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold expPolySum_2
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def auxDef_1235 (k H : ℕ) : ℕ :=
  auxDef_9006 k H + (H + 1) ^ skolemPeriod_2 k + auxDef_490 k H

theorem aux_lem_20881 : numberFieldPolyFinrankDef_43 auxDef_1235 := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, aux_sym_8921, hστ, hinj, aux_sym_8036, h_step_12611, hμ, h_step_40290, -, hD, h_step_46571, h_step_43576,
    hPc, hPe⟩ := number_field_poly_ne_zero_lem_2 hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, aux_sym_8921, hστ, fun r hr => ?_⟩
  have hL : 0 < skolemPeriod_2 k := Nat.factorial_pos _
  have h_step_49709 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => h_step_40290 i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, h_step_17208, -, h_step_27026, hQb, hQe⟩ := aux_lem_16504 K k H
    (skolemPeriod_2 k) (auxDef_9006 k H) n α P hnk hinj aux_sym_8036 h_step_12611
    (fun i => (h_step_43576 i).trans_le (h_step_49709 i)) hPc hL (fun ζ hζ => eq_of_number_field_finrank_lem_4 aux_sym_8921 hζ) r hr
  have hB1 : (auxDef_9006 k H : ℝ) ≤ auxDef_1235 k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have aux_sym_4104 : (((H + 1) ^ skolemPeriod_2 k : ℕ) : ℝ) ≤ auxDef_1235 k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have aux_sym_8842 : (auxDef_1790 k H (skolemPeriod_2 k) (auxDef_9006 k H) : ℝ) ≤
      auxDef_1235 k H := by
    exact_mod_cast Nat.le_add_left _ _
  have h_step_22761 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, aux_lem_14782 hB1 h_step_46571,
    fun i => aux_lem_14782 aux_sym_4104 (h_step_27026 i),
    fun i j => aux_lem_14782 aux_sym_8842 (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h_step_22761))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (h_step_17208 i))
  · have hσ := congrArg σ ((hPe (skolemPeriod_2 k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, eq_of_poly_ring_hom_lem_21] at hσ
    unfold expPolySum_2 at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ h_step_22761, one_mul]

theorem computable_lem_229 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem computable_lem_386 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem computable_lem_348 : Computable₂ auxDef_1235 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => computable_lem_229.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => skolemPeriod_2 p.1 :=
    (aux_lem_32490 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => auxDef_9006 p.1 p.2 := by
    unfold auxDef_9006
    exact mul (computable_lem_386.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => auxDef_490 p.1 p.2 := by
    unfold auxDef_490 auxDef_1790
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem aux_lem_25176 : computableDef_197 :=
  ⟨auxDef_1235, computable_lem_348, aux_lem_20881⟩

end aux_sym_5167.AuxNs191.AuxNs80
