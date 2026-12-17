import Proofs.General.AuxLemmas34
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly14
import Proofs.Matrix.MatrixComplexFinsetEq14
import Proofs.Matrix.MatrixTraceFinrank15
import Proofs.Matrix.MatrixLinearMapSubringEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_2832.aux_sym_2594 (aux_sym_2124 aux_sym_225 AuxNs5604)
open aux_sym_9078.aux_sym_3096 (aux_sym_5800)
variable {g r M : ℕ}

theorem aux_lem_13366 : aux_sym_6662.auxDef_9372 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, good, aux_sym_9404, gc⟩, -, aux_sym_8244, -⟩ g
  obtain ⟨M₀, p, h⟩ := good g
  refine ⟨M₀, p, fun M hM aux_sym_1133 r T k σ ⟨hT, _, hz, hk⟩ hσ => ?_⟩
  obtain ⟨c, 𝒯, G⟩ := h M hM aux_sym_1133
  have B := aux_sym_9404 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.aux_sym_7594 σ (by
    rw [aux_sym_9078.aux_sym_10572.aux_eq_lem_5501, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : aux_sym_5458 (g + r), AuxNs3229 ε ∧ AuxNs1940 (2 * M) (aux_sym_8626 ε.1) 1 ∧ aux_sym_47 γ.1 T₁ = aux_sym_47 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.aux_sym_6874 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, aux_sym_10572.aux_lem_8107 a, (aux_sym_10572.aux_sym_7709 _ _).symm⟩
  have aux_sym_1112 : RingHomComplexStruct2 σ T (aux_sym_47 ε.1 T₁) fun N => ε.1 * u N := ((aux_sym_8244 g r).1 _ _ _ _ m).2.1 _ _ _
    ((aux_sym_8244 g r).2 ε e0 (aux_sym_918.aux_sym_7137 (G.aux_sym_5190.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ aux_sym_1112⟩

theorem aux_eq_lem_4109 (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {N : ℕ} (hN : 0 < N) (x : aux_sym_6975 g → ℤ) (m : Fin r → ℤ) :
    aux_sym_2124 T (aux_sym_2859.aux_sym_53 N x) m = aux_sym_376 T fun i => ((aux_decl_220 x + up (-(N : ℤ) • m) : AuxStruct24 (g + r)) i : ℚ) / N := by
  have aux_sym_3759 : (N : ℚ) ≠ 0 := by positivity
  have := ((aux_sym_8407 g r).1 T hT).1 (fun i => x i / N) 0 fun l => m l
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Pi.zero_apply, Rat.cast_zero] at this
  rw [show (fun _ : Fin r => (0 : ℂ)) = 0 from rfl, add_zero] at this
  refine this.symm.trans (congrArg (aux_sym_376 T) (aux_eq_lem_3988 (fun i => by simp [aux_sym_7858, up]) (fun i => by simp [aux_sym_7858, up])
    (fun i => by simp [aux_sym_7858, up]) fun i => ?_))
  simp [aux_sym_7858, up]; field_simp

theorem aux_eq_lem_4753 {q : ℕ} (hq : 0 < q) (N : ℕ) (T : aux_sym_3628 (g + r)) (a : AuxStruct24 (g + r)) :
    (aux_sym_376 T fun i => (a i : ℚ) / N) = aux_sym_376 T fun i => (((q : ℤ) • a : AuxStruct24 (g + r)) i : ℚ) / (q * N : ℕ) := by
  have : (q : ℚ) ≠ 0 := by positivity
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_div_mul_left _ _ this]

theorem aux_sym_7946 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : aux_sym_6119 g M) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (n0 : aux_sym_2832.co M T (none, c₀) ≠ 0) (o : aux_sym_6554 r) (m : AuxStruct24 g) : ∃ c : aux_sym_6119 g M, aux_sym_9078.aux_sym_6091.AuxNs2220 m c ∧ aux_sym_2832.co M T (o, c) ≠ 0 := by
  obtain ⟨q, hq⟩ := h4
  have S := aux_lem_6276 aux_sym_10572.aux_lem_14703 (Nat.mul_pos hM one_pos) c₀ hT n0
  obtain ⟨e, he⟩ := S.nz ((-(4 * (M * (1 : ℕ))) : ℤ) • up (aux_sym_5312 o) + (M : ℤ) • aux_decl_220 m)
  have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i + 2 * e i = (c : ℕ) + 4 * k := fun i =>
    ⟨⟨((m i + 2 * e i) % 4).toNat, by omega⟩, (m i + 2 * e i) / 4, by simp only; omega⟩
  choose c k h using this
  have hq' : (M : ℤ) = 4 * q := by exact_mod_cast hq
  let c' : aux_sym_6119 g M := fun i => ⟨q * c i, (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) (by omega)).trans_eq (by omega)⟩
  have hc : ∀ i, ((c' i : ℕ) : ℤ) = q * (c i : ℕ) := fun i => Nat.cast_mul _ _
  refine ⟨c', fun i => ⟨e i - 2 * k i, by rw [hc, hq']; linear_combination (-4 * q : ℤ) * h i⟩, fun z => he ?_⟩
  have := S.aux_sym_5201 ((-(4 * (M * (1 : ℕ))) : ℤ) • up (aux_sym_5312 o) + (4 * (1 : ℕ) : ℤ) • aux_decl_220 fun i => ((c' i : ℕ) : ℤ)) k
  rw [aux_lem_9567 hM one_pos, F.aux_sym_138, z, zero_div, mul_zero] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [add_assoc, ← aux_eq_lem_2012, ← aux_eq_lem_14170]
  congr 2; funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; push_cast
  rw [hq']; linear_combination (4 * q : ℤ) * h i

theorem aux_sym_2787 (h4 : 4 ∣ M) (hM : 0 < M) (c₀ : aux_sym_6119 g M) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (n0 : aux_sym_2832.co M T (none, c₀) ≠ 0) : ∃ U, finsetDef_90 U ∧ ∀ c ∈ U, aux_sym_2832.co M T c ≠ 0 := by
  classical
  choose f f1 f2 using fun e => aux_sym_7946 h4 hM c₀ hT n0 none (aux_sym_106 e)
  refine ⟨Finset.univ.filter fun c => aux_sym_2832.co M T c ≠ 0, ⟨⟨Finset.univ.image f, ⟨?_, fun a => ?_⟩, fun c hc => ?_⟩,
    fun o => (aux_sym_7946 h4 hM c₀ hT n0 o 0).imp fun c h => by simpa using h.2⟩, fun c hc => (Finset.mem_filter.1 hc).2⟩
  · rw [Finset.card_image_of_injective _ fun e e' h => funext fun i => Fin.ext ?_]
    · simp [pow_add, ← mul_pow]
    · obtain ⟨k, hk⟩ := f1 e i
      obtain ⟨k', hk'⟩ := f1 e' i
      rw [h] at hk
      have : aux_sym_106 e i - aux_sym_106 e' i = 2 * (k' - k) := mul_left_cancel₀ (Nat.cast_ne_zero.2 hM.ne' : (M : ℤ) ≠ 0)
        (by linear_combination hk' - hk)
      have a := (e i).2
      have b := (e' i).2
      simp only [aux_sym_106] at this
      omega
  · refine ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ fun i => ⟨(a i % 2).toNat, by omega⟩), fun i => ?_⟩
    obtain ⟨k, hk⟩ := f1 (fun i => ⟨(a i % 2).toNat, by omega⟩) i
    have : aux_sym_106 (fun i => (⟨(a i % 2).toNat, by omega⟩ : Fin 2)) i = a i - 2 * (a i / 2) := by simp only [aux_sym_106]; omega
    exact ⟨k - a i / 2, by rw [this] at hk; linear_combination hk⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc
    simpa using f2 e

theorem sum_le_lem_137 {Γ ι : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t γ : Γ} (h : AuxNs5604 ν t) (s : Finset ι)
    {f : ι → ℂ} (hf : ∀ i, ν (f i) ≤ γ) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (h.2 _ _).trans (mul_le_mul' le_rfl (max_le ((hf i).trans (le_mul_of_one_le_left' (one_le_pow₀ h.1))) ih))

theorem aux_lem_30650 : aux_sym_2594.auxDef_12466 := by
  rintro ⟨-, -, -, -, -, ⟨-, aux_sym_8407, -⟩, -⟩ tr - g
  obtain ⟨e, gb⟩ := aux_decl_234 aux_sym_10572.aux_lem_14703 tr
  refine ⟨(Fintype.card (aux_sym_6975 g → Fin 2) + (g + 1)) * e, fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((aux_sym_8407 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M => ν (![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2)
  obtain ⟨R, aux_sym_3783⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2) := ⟨_, rfl⟩
  rw [← aux_sym_3783] at hR
  have aux_sym_6612 : ∀ a b, ν (aux_sym_2832.co M T a / aux_sym_2832.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := aux_sym_6612 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [aux_sym_638, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have aux_sym_7933 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (aux_sym_6975 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, aux_eq_lem_2448 aux_sym_7933, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sum_le_lem_137 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (aux_lem_6276 aux_sym_10572.aux_lem_14703 aux_sym_7933 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [aux_eq_lem_2012, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => aux_sym_6612 _ _)
    ((aux_sym_2787 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.aux_sym_138, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (aux_sym_6612 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (aux_decl_220 x + up (-(N : ℤ) • m))) n (sum_lem_19 M (by
      simp only [Pi.smul_apply, Pi.add_apply, aux_eq_zero_lem_2056, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [aux_eq_lem_3701 hM, aux_sym_10572.aux_eq_lem_8092, ← aux_eq_lem_4753 four_pos, ← aux_eq_lem_4109 aux_sym_8407 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (aux_sym_6975 g → Fin 2))))).trans ?_))
  rw [aux_sym_3783, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × aux_sym_3063 g r M × aux_sym_3063 g r M => ν ((![1, 1 / 2] p.1 * aux_sym_638 (aux_sym_2832.co M T) p.2) ^ _))
    (Finset.mem_univ p)

open Classical in
def aux_sym_5955 {K : ℕ} (d : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin K) (a : AuxStruct24 (g + r)) : AuxStruct24 (g + r) := fun i =>
  if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i

theorem aux_eq_lem_3741 {K : ℕ} (K0 : 0 < K) {A : AuxNs196 (g + r) ℤ}
    (row : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) :
    ∃ d : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin K, ∀ a, (∀ i, (K : ℤ) ∣ (A *ᵥ a) i - aux_sym_5955 d a i) ∧ aux_sym_10572.aux_sym_255 (A *ᵥ a) = aux_sym_10572.aux_sym_255 (aux_sym_5955 d a) := by
  have aux_sym_3389 : ∀ x : ℤ, 0 ≤ x % K := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨fun p => ⟨(A p.1 p.2 % K).toNat, (Int.toNat_lt (aux_sym_3389 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩,
    fun a => ⟨fun i => ?_, (aux_sym_10572.aux_eq_lem_8250 row a).trans (funext fun j => (if_pos ⟨j, rfl⟩).symm)⟩⟩
  rw [aux_sym_5955]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact congrFun (aux_sym_10572.aux_eq_lem_8250 row a) j⟩
  · refine AuxNs2418.aux_lem_30385 (fun i j => ?_) a i
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (aux_sym_3389 _)]
    exact Int.dvd_self_sub_emod

theorem aux_lem_10217 : aux_sym_2594.auxDef_5494 := by
  rintro ⟨-, -, -, -, -, ⟨-, aux_sym_8407, -⟩, -⟩ g r M hM
  classical
  obtain ⟨c, hc⟩ := ((aux_sym_5800.const 2).mul (aux_sym_5800.aux_decl_6.pow 2)).mul (((aux_sym_5800.const 2).mul (((aux_sym_5800.const M).mul aux_sym_5800.aux_decl_6).pow 2)).pow
    (Fintype.card (aux_sym_6975 (g + r) × aux_sym_6975 (g + r))))
  refine ⟨c, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have aux_sym_7933 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := AuxNs2418.aux_lem_30912 p2
  let s : AuxStruct24 (g + r) → ℂ := fun a => aux_sym_376 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := aux_sym_6119 g M × (aux_sym_6975 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → AuxStruct24 (g + r) := fun p => (M : ℤ) • (aux_decl_220 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → AuxStruct24 (g + r) := fun p => (N : ℤ) • aux_sym_10572.aux_sym_7281 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := aux_sym_2859.aux_decl_182 aux_sym_2859.aux_lem_16067 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (aux_sym_5955 d.2 (a₁ p)) / s (aux_sym_5955 d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := aux_eq_lem_3741 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (aux_sym_5955 d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (aux_sym_10572.aux_sym_1626 hT.1 aux_sym_7933 (hd a).1 (hd a).2))
    obtain ⟨i, hi, aux_sym_1143⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact aux_sym_1143
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have aux_sym_3389 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : aux_sym_6975 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (aux_sym_3389 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (aux_sym_3389 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((aux_sym_8407 g r).1 T hT).2.2.2 M (none, c₀)).2, aux_eq_lem_4109 aux_sym_8407 hT hN, aux_sym_10572.aux_sym_2649 hM, aux_eq_lem_4753 hN M, mul_comm N,
      aux_sym_10572.aux_sym_1626 hT.1 hN (b := aux_decl_220 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨aux_decl_220 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          aux_eq_lem_14170, aux_eq_lem_2012]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), aux_eq_lem_4753 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))

end aux_sym_2832.aux_sym_7288.K
