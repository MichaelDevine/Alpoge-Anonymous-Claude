import Proofs.CoreArithmetic.PositivityInjNeZero
import Proofs.CoreArithmetic.Subspace2CoreArithmeticLt
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph264
import Proofs.MatrixLinear.Subspace2CombinatoricsGraph684
import Proofs.CoreArithmetic.Subspace2CoreArithmetic2172
import Proofs.CoreArithmetic.Subspace2NormLeAbs
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph684
import Proofs.CoreArithmetic.Subspace2LinearRecurrenceEqPart3
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraphLePart2

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem nat_deg_eq_lem_56 {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly a).Monic ∧ (recurrenceCharPoly a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold recurrenceCharPoly
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem artin_galois_eq_lem_10064 {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (sumDef_112 k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly a).map (algebraMap ℚ F) := by
  unfold sumDef_112 recurrenceCharPoly
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem artin_galois_eq_lem_8586 {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsLinearRecurrence a u)
    (R : Type*) [CommRing R] : IsSumEqPred6 k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem abs_eq_zero_lem_4 {a b : ℕ} (h : a ≤ b) : torsionBound a ≤ torsionBound b := by
  unfold torsionBound
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem artin_galois_eq_of_finrank_lem {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ skolemPeriod k = 1 := by
  obtain ⟨L, h_le_hyp_4022, h_le_hyp_12380, h_step_hyp_14332⟩ := combinatorics_graph_eq_lem_5240 K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial h_le_hyp_4022 (h_le_hyp_12380.trans (abs_eq_zero_lem_4 hK))
  rw [skolemPeriod, hd, pow_mul, h_step_hyp_14332 ζ hζ, one_pow]

theorem FinrankInjSumStruct2 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsRecurrence k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, IsNormLePred10 (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      IsNormLePred10 (coreArithmeticDef_1886 k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, IsNormLePred10 (coreArithmeticDef_1886 k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = expPolySum α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, h_step_hyp_35008⟩ := nat_deg_eq_lem_56 a
  set f := recurrenceCharPoly a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have h_mem_hyp_232 : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have h_step_hyp_47738 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨h_step_hyp_47738⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← h_step_hyp_35008, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have mvpoly_poly_coeff_eq_lem_106 : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact mvpoly_poly_coeff_eq_lem_106 ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have h_step_hyp_62686 : g.Splits := IsSplittingField.splits M f
  have h_nat_deg_le_hyp_24 : g.natDegree = k := by rw [hg, natDegree_map, h_step_hyp_35008]
  have h_step_hyp_59520 : Multiset.card g.roots = k := by rw [← h_step_hyp_62686.natDegree_eq_card_roots, h_nat_deg_le_hyp_24]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have matrix_linear_mem_lem_2216 : (sumDef_112 k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    artin_galois_eq_lem_10064 a M
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x : M, aeval x (sumDef_112 k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← matrix_linear_mem_lem_2216]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have coeff_ne_zero_of_val_lem : ∀ s, α s ≠ 0 := fun s h => by
    have := witt_subspace_prop_of_mvpoly_poly_lem_138 s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have h_step_hyp_14310 : ∀ s, IsNormLePred10 (H + 1) (α s) := fun s =>
    core_arithmetic_eq_lem_16236 M k H _ (fun i => ha _) (α s) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← h_step_hyp_59520, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have h_lt_hyp_1674 : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, h_step_hyp_52604, h_eq_hyp_4996, hPc, hPe⟩ := matrix_linear_eq_lem_6038 core_arithmetic_eq_lem_16672 M k H _ α
    μ (fun i : Fin k => u i) hinj coeff_ne_zero_of_val_lem h_step_hyp_14310 hμ (fun i => hu0 i i.2)
  have h_mem_hyp_3346 : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, h_lt_hyp_1674 s]
    · exact (natDegree_lt_iff_degree_lt h).2 (h_eq_hyp_4996 s)
  have h1 : IsSumEqPred6 k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := artin_galois_eq_lem_8586 hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have matrix_linear_eq_lem_5150 : ∀ m : ℕ, expPolySum α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (h_mem_hyp_3346 s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : IsSumEqPred6 k (fun i => a (Fin.rev i)) (expPolySum α P) := by
    intro m
    simp only [matrix_linear_eq_lem_5150, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := combinatorics_graph_eq_lem_3698 M k (fun i => a (Fin.rev i)) (α s) (μ s) (coeff_ne_zero_of_val_lem s)
      (by rw [matrix_linear_mem_lem_2216]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have core_arithmetic_eq_lem_7230 := core_arithmetic_eq_lem_20274.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have h_le_hyp_15172 : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h_step_hyp_26218 : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← h_le_hyp_15172, eval_map, eval₂_hom, hx, map_zero]
  have h_step_hyp_22072 : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have mvpoly_poly_coeff_eq_lem_106 : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [h_step_hyp_59520, h_nat_deg_le_hyp_24]), h_le_hyp_15172]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [mvpoly_poly_coeff_eq_lem_106]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have h_exists_hyp_336 : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (h_step_hyp_26218 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, h_step_hyp_22072]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, IsPolyCoeffNatDegLePred6, hστ, hinj, coeff_ne_zero_of_val_lem, h_step_hyp_14310, hμ,
    h_lt_hyp_1674, h_exists_hyp_336, hD, h_step_hyp_52604, h_mem_hyp_3346, hPc, fun m => congrFun core_arithmetic_eq_lem_7230 m⟩


theorem combinatorics_graph_prop_lem_684 {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : IsNormLePred10 R x) : IsNormLePred10 R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem artin_galois_eq_lem_3812 {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (expPolySum α P m) = expPolySum (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold expPolySum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def artinGaloisDef_172 (k H : ℕ) : ℕ :=
  coreArithmeticDef_1886 k H + (H + 1) ^ skolemPeriod k + coreArithmeticDef_156 k H

theorem artin_galois_eq_lem_6554 : IsFinrankCoeffExistsPred8 artinGaloisDef_172 := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, IsPolyCoeffNatDegLePred6, hστ, hinj, coeff_ne_zero_of_val_lem, h_step_hyp_14310, hμ, h_lt_hyp_1674, -, hD, h_step_hyp_52604, h_mem_hyp_3346,
    hPc, hPe⟩ := FinrankInjSumStruct2 hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, IsPolyCoeffNatDegLePred6, hστ, fun r hr => ?_⟩
  have hL : 0 < skolemPeriod k := Nat.factorial_pos _
  have h_le_hyp_13728 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => h_lt_hyp_1674 i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, h_ne_zero_hyp_604, -, h_log_hyp_264, hQb, hQe⟩ := combinatorics_graph_eq_lem_3042 K k H
    (skolemPeriod k) (coreArithmeticDef_1886 k H) n α P hnk hinj coeff_ne_zero_of_val_lem h_step_hyp_14310
    (fun i => (h_mem_hyp_3346 i).trans_le (h_le_hyp_13728 i)) hPc hL (fun ζ hζ => artin_galois_eq_of_finrank_lem IsPolyCoeffNatDegLePred6 hζ) r hr
  have hB1 : (coreArithmeticDef_1886 k H : ℝ) ≤ artinGaloisDef_172 k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have val_fld_2436 : (((H + 1) ^ skolemPeriod k : ℕ) : ℝ) ≤ artinGaloisDef_172 k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have val_fld_5392 : (coreArithmeticDef_390 k H (skolemPeriod k) (coreArithmeticDef_1886 k H) : ℝ) ≤
      artinGaloisDef_172 k H := by
    exact_mod_cast Nat.le_add_left _ _
  have h_eq_hyp_4036 : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, combinatorics_graph_prop_lem_684 hB1 h_step_hyp_52604,
    fun i => combinatorics_graph_prop_lem_684 val_fld_2436 (h_log_hyp_264 i),
    fun i j => combinatorics_graph_prop_lem_684 val_fld_5392 (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h_eq_hyp_4036))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (h_ne_zero_hyp_604 i))
  · have hσ := congrArg σ ((hPe (skolemPeriod k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, artin_galois_eq_lem_3812] at hσ
    unfold expPolySum at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ h_eq_hyp_4036, one_mul]

theorem computable_eq_lem_380 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem artin_galois_eq_lem_4670 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem computable_eq_lem_546 : Computable₂ artinGaloisDef_172 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => computable_eq_lem_380.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => skolemPeriod p.1 :=
    (computable_eq_lem_1292 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => coreArithmeticDef_1886 p.1 p.2 := by
    unfold coreArithmeticDef_1886
    exact mul (artin_galois_eq_lem_4670.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => coreArithmeticDef_156 p.1 p.2 := by
    unfold coreArithmeticDef_156 coreArithmeticDef_390
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem artin_galois_eq_lem_7912 : IsComputableExistsPred228 :=
  ⟨artinGaloisDef_172, computable_eq_lem_546, artin_galois_eq_lem_6554⟩

end Arithmetic2.Roth.Positivity
