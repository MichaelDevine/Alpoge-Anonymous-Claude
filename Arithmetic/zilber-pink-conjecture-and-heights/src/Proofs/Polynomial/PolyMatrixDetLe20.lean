import Proofs.MvPolynomial.MvpolyComplexDist
import Proofs.Complex.ComplexLe4
import Proofs.Polynomial.PolyMatrixFinrankEq4
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.Polynomial.PolyAevalEvalLe
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_6671.aux_sym_2902.AuxNs2056 aux_sym_2832.LT.AuxNs4376 AuxNs6218
open aux_sym_9078 (AuxNs196 aux_sym_6975)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] aux_sym_4729.A

open Polynomial in
theorem aux_lem_17504 {R : ℕ} {c : ℤ} (h : aux_sym_4729.aux_sym_1701 R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem aux_sym_6920 {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem aux_lem_18046 {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (aux_sym_5035 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [aux_sym_5035] using h (e (.inl i)), fun i => by simpa [aux_sym_5035] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [aux_sym_5035] using h.1 i, by simpa [aux_sym_5035] using h.2 i]⟩
theorem sum_eq_lem_97 {g n : ℕ} (b : Fin n → AuxNs196 g ℤ) (a : aux_sym_3583 n ℤ) (p q) : aux_sym_74 ℤ b a p q = ∑ i, a i * b i p q := by
  rw [aux_eq_lem_14167, Matrix.sum_apply]; rfl
theorem aux_le_lem_3621 {g R : ℕ} {B : AuxNs6218 g} {b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ} (s : AuxNs5875.aux_sym_8460 B R) (ρ : B.ρ = aux_sym_74 ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, aux_eq_lem_14652] at this
  exact aux_lem_17504 this

variable {g : ℕ} {B B' : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {E₂ : AuxStruct54} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ} {b' : Fin B'.aux_sym_9779.n → AuxNs196 g ℤ} {b₂ : Fin B₂.aux_sym_9779.n → AuxNs196 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : aux_sym_8736 e e₂ b b' b₂ Λ)
include h
theorem aux_sym_8736.aux_decl_53 {R : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 R) (hg : g ≤ R) (n1 : B.aux_sym_9779.n ≤ R) (aux_sym_6544 : B'.aux_sym_9779.n ≤ R) (aux_sym_1186 : B₂.aux_sym_9779.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (aux_sym_7098 : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ aux_sym_4729.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := aux_sym_1139 (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : aux_sym_3583 E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, aux_lem_18046 (|·| ≤ ((1 : ℕ) : ℤ)), aux_lem_18046 (|·| ≤ ((1 : ℕ) : ℤ)), aux_lem_18046 (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ aux_sym_4729.A 9 R := Int.ofNat_le.2 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide))
  have m (t : aux_sym_3583 B₂.aux_sym_9779.n ℤ) (p : aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) : (of (fun (p : aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      aux_sym_74 ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (sum_eq_lem_97 b₂ t p.1 p.2).symm
  rw [show Λ i k = aux_sym_5035 B₂.e s (aux_sym_5035 e d d') i by rw [← u]; simp]
  refine (aux_lem_18046 (|·| ≤ (aux_sym_4729.A 9 R : ℤ))).2 ⟨fun j => (aux_sym_6920 (X := R * (1 * R))
    (M := of fun (p : aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (aux_sym_7098 ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (aux_lem_18046 (|·| ≤ (aux_sym_4729.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, aux_eq_lem_6402, reindex_apply, submatrix_apply]
    rcases (aux_sym_2832.aux_sym_7858 g g).symm p.1 with x | x <;> rcases (aux_sym_2832.aux_sym_7858 g g).symm p.2 with y | y
    · exact (congrArg abs (sum_eq_lem_97 b a x y)).trans_le ((aux_sym_5562.aux_sym_2926 o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (sum_eq_lem_97 b' a' x y)).trans_le ((aux_sym_5562.aux_sym_2926 o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ aux_sym_6544)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem aux_sym_8736.aux_lem_9661 (l : aux_sym_2832.aux_sym_3875) (G : aux_sym_2832.AuxStruct184) (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) {R₀ R : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 R) (sz : aux_sym_4729.AuxNs4961.aux_sym_1601 B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : aux_sym_4729.auxDef_12768 E₂ R₀) (aux_sym_2767 : aux_sym_4729.AuxNs3778 E₂ R₀ R) : ∃ c ≤ aux_sym_4729.A 36 R, ∀ U N y, E₂.aux_sym_5787 U y → E₂.AuxNs313 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.AuxNs313 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := aux_sym_10448 B₂.E R aux_sym_8675 sz
  obtain ⟨k, aux_sym_1352, hk⟩ := aux_sym_4729.AuxNs4961.eval_le_lem_25 ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk aux_sym_1352
  have : R ≤ R := le_rfl
  refine ⟨k, aux_sym_1352.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 x.lv x.aux_sym_6849 t o).1
  obtain ⟨v, aux_sym_2167⟩ := ((x.aux_sym_10256 E₂ _ _ o').2.1 N).1 (aux_sym_122.aux_lem_17073 t d)
  have s : AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) (R * N ^ 2) := aux_sym_463.aux_sym_5684 aux_sym_2167 o' fun i => Submodule.subset_span ⟨(aux_sym_2167.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast aux_sym_2767 _ _ N v q o' aux_sym_2167 j i⟩
  obtain ⟨N', nb, aux_sym_9054⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (aux_sym_5562.aux_sym_294 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (aux_sym_122.aux_eq_lem_11509 _ _).symm, fun i => aux_sym_5562.aux_sym_2926 (hA i) v⟩))).1 _
    (h.aux_sym_8738.aux_sym_9307 (fun w => by rw [eq_of_matrix_lem_420, h.aux_sym_1028]) (h.aux_sym_9606 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.aux_decl_416 G.f.fld_267 G.f.fld_1768 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert aux_sym_122.aux_lem_17073 i aux_sym_9054 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (aux_sym_5088 γ⁻¹), show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 γ).2, one_mulVec]
omit h

theorem aux_lem_16460 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) {F : ℕ → ℕ} (aux_sym_8744 : aux_sym_4729.AuxStruct114 F) (re : aux_sym_4729.auxDef_12687 F) : AuxNs5875.auxDef_4554 F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨b', ρ', m'⟩ := eq_of_linear_map_lem_29 B'.aux_sym_10830
  obtain ⟨b₂, ρ₂, m₂⟩ := eq_of_linear_map_lem_29 B₂.aux_sym_10830
  obtain ⟨Λ, h⟩ := aux_exists_lem_402 p p₂ m m' m₂
  have u (R) := (AuxNs5875.aux_lt_lem_777 aux_sym_8744 R).le
  have aux_sym_8753 := (u R).trans (u _)
  have h_step_1143 : aux_sym_4729.aux_sym_2788 E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, aux_sym_3044, hc⟩ := h.aux_lem_9661 a.l a.G x aux_sym_10448 (R := F (F R)) (sd.1.trans aux_sym_8753) ⟨s₂.2.2.1.2.1.1.trans aux_sym_8753, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans aux_sym_8753⟩ (sd.2.1.1.trans aux_sym_8753)
    (fun i k => (h.aux_decl_53 sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (aux_le_lem_3621 s ρ) (aux_le_lem_3621 s' ρ') (aux_le_lem_3621 s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((aux_sym_8744.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ h_step_1143).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (aux_sym_3044.trans (AuxNs5875.aux_le_lem_3118 aux_sym_8744 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, aux_sym_1112⟩ := (aux_iff_lem_1123 _ _).1 u.1
  refine and_congr ((aux_lem_4089 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (aux_lem_4089 B m1) (aux_lem_4089 B' aux_sym_1112))).symm))
    (and_congr h.aux_sym_8738.aux_sym_60 ?_)
  rw [h.aux_decl_311 a.l m1 aux_sym_1112, ← eq_of_matrix_lem_420]
  exact h.aux_sym_8738.aux_sym_208
theorem aux_lem_5674 {F G : ℕ → ℕ} (h : AuxNs5875.auxDef_4554 F) (l : ∀ R, F R ≤ G R) : AuxNs5875.auxDef_4554 G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem aux_lem_10245 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) : AuxNs5875.auxDef_2594 := fun _ _ p =>
  aux_lem_5674 (aux_lem_16460 a x aux_sym_10448 p.aux_sym_8744.toAuxStruct114 p.red) (AuxNs5875.aux_le_lem_8743 p.aux_sym_8744.toAuxStruct114 (by norm_num))
end AuxNs1671.T
