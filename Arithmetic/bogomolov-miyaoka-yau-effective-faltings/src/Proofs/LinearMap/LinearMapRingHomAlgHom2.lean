import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

namespace AuxNs2873

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

def linearMapRingHomDef (hC : algHomDef_52) (X : Frame k F) (m : ℤ) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := aux_decl_138 X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [aux_decl_138, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [aux_decl_138, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem aux_eq_lem_7602 (hC : algHomDef_52) (X : Frame k F) (m : ℤ) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1)
    (i : ℤ) (q : F) : linearMapRingHomDef hC X m hz i q = aux_decl_138 X m z P i q := rfl

theorem aux_ne_zero_lem_333 (hC : algHomDef_52) (X : Frame k F) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, h_step_45126, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.aux_decl_4 z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.aux_decl_4 z 1 z = 1 := by
    have h3 := h_step_45126 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem aux_eq_lem_14505 (hC : algHomDef_52) (X : Frame k F) (m : ℤ) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1)
    (i j : ℤ) : aux_decl_138 X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, h_step_45126, hcst, -⟩ := hC k F X P z hz
  rw [aux_decl_138, mul_div_assoc, div_self (zpow_ne_zero m (aux_ne_zero_lem_333 hC X hz)), ← map_one (algebraMap k F), h_step_45126, hcst]
  simp only [sub_eq_zero]

theorem aux_eq_zero_lem_1549 (hC : algHomDef_52) (X : Frame k F) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) (g : F)
    {l : ℤ} (hl : l < P.aux_sym_61 g) : P.aux_decl_4 z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem aux_iff_lem_1154 (hC : algHomDef_52) (X : Frame k F) (m : ℤ) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1) (i : ℤ)
    (q : F) : (∀ l < i, aux_decl_138 X m z P l q = 0) ↔ P.aux_decl_218 (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, aux_sym_1561, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (aux_sym_1561 i _).symm

theorem aux_lem_30179 (hL : AuxNs2638) (hC : algHomDef_52) (X : Frame k F) (z : aux_sym_9762 k F → F)
    (hz : ∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1) (m : ℤ) (q : F) :
    {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, aux_sym_9762.aux_decl_218]
  refine ((hL.fld_2726 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem aux_lem_20102 (hL : AuxNs2638) (hC : algHomDef_52) (X : Frame k F) (z : aux_sym_9762 k F → F)
    (hz : ∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : aux_sym_9762 k F × ℕ => aux_decl_138 X m (z x.1) x.1 (aux_sym_6568 x.2) q).Finite := by
  have hB := aux_lem_30179 hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.aux_sym_61 (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, aux_decl_138] at hx
  have h_step_21078 : ¬ P.aux_decl_218 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [aux_sym_6568]; omega))
  refine Set.mem_prod.2 ⟨h_step_21078, ?_⟩
  have h1 : (-(P.aux_sym_61 (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.aux_sym_61 (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.aux_sym_61 (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 h_step_21078)
  have h2 := Int.self_le_toNat (-(P.aux_sym_61 (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (aux_eq_zero_lem_1549 hC X (hz P) _ (by simp only [aux_sym_6568]; omega))

theorem aux_lem_23265 (hC : algHomDef_52) (X : Frame k F) (m : ℤ) {P : aux_sym_9762 k F} {z : F} (hz : P.aux_sym_61 z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    aux_decl_138 X m z P (aux_sym_6568 j) (∑ j' ∈ J, w j' • (z ^ aux_sym_6568 j' * X.D z ^ m)) = w j := by
  rw [← aux_eq_lem_7602 hC X m hz, map_sum]
  simp only [map_smul, aux_eq_lem_7602, aux_eq_lem_14505 hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, aux_sym_6568 j = aux_sym_6568 j' ↔ j' = j := by
    intro j'
    simp only [aux_sym_6568]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : AuxNs2638) (hC : algHomDef_52) (X : Frame k F) (n : ℤ) (z : aux_sym_9762 k F → F)
    (hz : ∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1) (Q : aux_sym_9762 k F) (v : aux_sym_9762 k F × ℕ →₀ k) :
    ∃ q, ∀ y : aux_sym_9762 k F × ℕ, y.1 ≠ Q → aux_decl_138 X n (z y.1) y.1 (aux_sym_6568 y.2) q = v y := by
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := hL.fld_2416 k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ aux_sym_6568 j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra aux_sym_6589
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 aux_sym_6589, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (aux_iff_lem_1154 hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ aux_sym_6568 j * X.D (z P) ^ n))).2
      (by simpa using aux_sym_1386 P hS) (aux_sym_6568 j) (by simp only [aux_sym_6568]; omega)
    rw [← aux_eq_lem_7602 hC X n (hz P), map_sub] at h1
    simp only [aux_eq_lem_7602] at h1
    rw [aux_lem_23265 hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have aux_sym_6589 : v (P, j) = 0 := by
      by_contra aux_sym_6589
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 aux_sym_6589, rfl⟩)
    have h2 := (aux_iff_lem_1154 hC X n (hz P) 0 q).2 (by rw [hK]; simpa using aux_sym_5010 P hS hPQ) (aux_sym_6568 j)
      (by simp only [aux_sym_6568]; omega)
    rw [h2, aux_sym_6589]
