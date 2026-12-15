module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisField
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3454DetNatDeg

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField Corollaries.Curves Arithmetic2.V

namespace ArtinGaloisValNs

section Val
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem artin_galois_eq_lem_2930 {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [CoreArithmeticNs62.val, h, ↓reduceDIte]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [artin_galois_eq_lem_2930 z (zero_mem _)]
  exact map_zero z.φ

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [artin_galois_eq_lem_2930 z (one_mem _)]
  exact map_one z.φ

theorem sum_mem_lem (n : ℕ) : z.val (n : K) = n := by
  rw [artin_galois_eq_lem_2930 z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [artin_galois_eq_lem_2930 z (add_mem ha hb), artin_galois_eq_lem_2930 z ha, artin_galois_eq_lem_2930 z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [artin_galois_eq_lem_2930 z (mul_mem ha hb), artin_galois_eq_lem_2930 z ha, artin_galois_eq_lem_2930 z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem artin_galois_eq_zero_lem_8 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [artin_galois_eq_lem_2930 z (pow_mem ha n), artin_galois_eq_lem_2930 z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem polynomial_rings_ne_zero_lem_4 {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := artin_galois_mem_lem_24 z hg hi
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

theorem core_arithmetic_le_lem_10 {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section IsFinrankCoeffValExistsPred
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : CoreArithmeticNs62 K F) (s : F)

def defect (g : K) : F := D' (z.val g) - z.val (D g) * s

def artinGaloisDef_986 : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem convex_measure_le_lem_1772 : defect D D' z s 0 = 0 := by
  simp only [defect, map_zero, artin_galois_eq_zero_lem_6, zero_mul, sub_zero]

theorem convex_measure_eq_lem_908 : defect D D' z s 1 = 0 := by
  simp only [defect, Derivation.map_one_eq_zero, tensor_liouville_eq_zero_lem_2, artin_galois_eq_zero_lem_6, zero_mul, sub_zero]

theorem sum_mem_lem_1176 {a b : K} (ha : a ∈ artinGaloisDef_986 D z) (hb : b ∈ artinGaloisDef_986 D z) :
    defect D D' z s (a + b) = defect D D' z s a + defect D D' z s b := by
  simp only [defect]
  rw [artin_galois_mem_lem_22 z ha.1 hb.1, map_add, map_add, artin_galois_mem_lem_22 z ha.2 hb.2]
  ring

theorem val_lt_lem_180 {a b : K} (ha : a ∈ artinGaloisDef_986 D z) (hb : b ∈ artinGaloisDef_986 D z) :
    defect D D' z s (a * b) = z.val a * defect D D' z s b + z.val b * defect D D' z s a := by
  simp only [defect]
  rw [artin_galois_mem_lem_24 z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [artin_galois_mem_lem_22 z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), artin_galois_mem_lem_24 z ha.1 hb.2, artin_galois_mem_lem_24 z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ artinGaloisDef_986 D z ∧ defect D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, convex_measure_le_lem_1772⟩
  one_mem' := ⟨one_mem _, convex_measure_eq_lem_908⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [sum_mem_lem_1176 ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [val_lt_lem_180 ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem val_lt_lem_172 {y : K} (hy : y ∈ artinGaloisDef_986 D z) (n : ℕ) :
    defect D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * defect D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, val_lt_lem_180 (pow_mem hy _) hy, ih, artin_galois_eq_zero_lem_8 z hy.1]
    push_cast
    ring

theorem deriv_mem_of_coeff_lem_2 {y : K} (hy : y ∈ artinGaloisDef_986 D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ artinGaloisDef_986 D z ∧ (derivative p).eval y ∈ z.A ∧
      defect D D' z s (p.eval y) = z.val ((derivative p).eval y) * defect D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ artinGaloisDef_986 D z ∧ (derivative q).eval y ∈ z.A ∧
      defect D D' z s (q.eval y) = z.val ((derivative q).eval y) * defect D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', h_step_hyp_9328⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [sum_mem_lem_1176 hq hr, h_step_hyp_9328, hrd, artin_galois_mem_lem_22 z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, convex_measure_le_lem_1772, artin_galois_eq_zero_lem_6, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [val_lt_lem_180 ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [convex_measure_eq_lem_908, artin_galois_eq_zero_lem_6]
    | succ m =>
      rw [val_lt_lem_172 hy m, artin_galois_mem_lem_24 z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        artin_galois_mem_lem_24 z ha.1.1 (natCast_mem _ _), sum_mem_lem, artin_galois_eq_zero_lem_8 z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end IsFinrankCoeffValExistsPred

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def abelianHeightsDef_36 (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1390 (t y : K) (P : k[X][X]) : abelianHeightsDef_36 t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem deriv_ne_zero_lem_24 [CharZero k] {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) :
    abelianHeightsDef_36 t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = abelianHeightsDef_36 t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => CombinatoricsGraphNs348.artin_galois_eq_lem_2492 t p)
  have h := (CombinatoricsGraphNs348.separable_prop_lem hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def artinGaloisDef_70 (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], abelianHeightsDef_36 t y Q ≠ 0 ∧ g = abelianHeightsDef_36 t y P / abelianHeightsDef_36 t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [abelianHeightsDef_36]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : abelianHeightsDef_36 t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem mvpoly_poly_ne_zero_lem_52 {G : k[X][X]} {t y : K} (hM : Corollaries.Curves.IsModel G t y) (g : K) :
    ∃ P Q : k[X][X], abelianHeightsDef_36 t y Q ≠ 0 ∧ g = abelianHeightsDef_36 t y P / abelianHeightsDef_36 t y Q := by
  have hle : k⟮t, y⟯ ≤ artinGaloisDef_70 t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [abelianHeightsDef_36]⟩
    · exact ⟨X, 1, by simp, by simp [abelianHeightsDef_36]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def mvpolyPolyDef_422 (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem coeff_mem_lem_150 (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ mvpolyPolyDef_422 P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end ArtinGaloisValNs

open ArtinGaloisValNs in
theorem deriv_exists_lem_26 : ArtinGaloisValNs := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using mvpoly_poly_ne_zero_lem_52 hM
  obtain ⟨Γ', h_step_hyp_63162⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (abelianHeightsDef_36 t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (abelianHeightsDef_36 t y (Q g))⁻¹) ∪ Γ.image (fun g => D (abelianHeightsDef_36 t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_45954, h_cont_hyp_36⟩ : ∃ h_step_hyp_45954 : Finset k, h_step_hyp_45954 = mvpolyPolyDef_422 G ∪ Γ.biUnion (fun g => mvpolyPolyDef_422 (P g) ∪ mvpolyPolyDef_422 (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, core_arithmetic_exists_lem_630⟩ := hP k K G t y hM Γ' h_step_hyp_45954
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, val_fld_1804, ht, hy⟩ := core_arithmetic_exists_lem_630 F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have h_eq_hyp_6100 : ∀ x ∈ ({t, y, D y, (abelianHeightsDef_36 t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [h_step_hyp_63162]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have h_card_le_hyp_318 : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [h_step_hyp_63162]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨h_card_le_hyp_318, hz.2⟩, val_fld_1804, ht, hy, fun D' h_step_hyp_24056 hD' g hg => ?_⟩
  have hconst : ∀ c ∈ h_step_hyp_45954, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨h_step_hyp_61688, h_exp_le_hyp_16⟩ := val_fld_1804 c (hz₀.1 c (hsub hc))
    refine ⟨⟨h_step_hyp_61688, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [defect, Derivation.map_algebraMap, artin_galois_eq_zero_lem_6, zero_mul, sub_zero, h_exp_le_hyp_16, hD']
  have hcoeff : ∀ R : k[X][X], mvpolyPolyDef_422 R ⊆ h_step_hyp_45954 → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (coeff_mem_lem_150 R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨h_eq_hyp_6100 t (by simp), by rw [h_step_hyp_24056]; exact one_mem _⟩, ?_⟩
    simp only [defect, h_step_hyp_24056, tensor_liouville_eq_zero_lem_2, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], mvpolyPolyDef_422 R ⊆ h_step_hyp_45954 → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact core_arithmetic_le_lem_10 htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have h_cont_hyp_150 : mvpolyPolyDef_422 G ⊆ h_step_hyp_45954 := by
    rw [h_cont_hyp_36]
    exact Finset.subset_union_left
  have hyw : y ∈ artinGaloisDef_986 D z := ⟨h_eq_hyp_6100 y (by simp), h_eq_hyp_6100 (D y) (by simp)⟩
  obtain ⟨-, h_eq_hyp_7670, h_step_hyp_50860⟩ := deriv_mem_of_coeff_lem_2 hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G h_cont_hyp_150 i)
  rw [derivative_map, ← polynomial_rings_eq_of_mvpoly_poly_lem_1390] at h_eq_hyp_7670 h_step_hyp_50860
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1390, show abelianHeightsDef_36 t y G = 0 from hM.root, convex_measure_le_lem_1772] at h_step_hyp_50860
  have coeff_ne_zero_of_val_lem := polynomial_rings_ne_zero_lem_4 z h_eq_hyp_7670 (h_eq_hyp_6100 _ (by simp)) (deriv_ne_zero_lem_24 hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp h_step_hyp_50860.symm).resolve_left coeff_ne_zero_of_val_lem⟩
  have zmodDef_48 : ∀ R : k[X][X], mvpolyPolyDef_422 R ⊆ h_step_hyp_45954 → abelianHeightsDef_36 t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1390]
    exact core_arithmetic_le_lem_10 hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : mvpolyPolyDef_422 (P g) ⊆ h_step_hyp_45954 := fun c hc => by
    rw [h_cont_hyp_36]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have matrix_linear_eq_lem_12664 : mvpolyPolyDef_422 (Q g) ⊆ h_step_hyp_45954 := fun c hc => by
    rw [h_cont_hyp_36]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := zmodDef_48 _ matrix_linear_eq_lem_12664
  have hinv : (abelianHeightsDef_36 t y (Q g))⁻¹ ∈ artinGaloisDef_986 D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [h_step_hyp_63162]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have h_step_hyp_11768 := val_lt_lem_180 (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), convex_measure_eq_lem_908, hQf.2, mul_zero, add_zero] at h_step_hyp_11768
  have h_step_hyp_48188 : (abelianHeightsDef_36 t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp h_step_hyp_11768.symm).resolve_left (polynomial_rings_ne_zero_lem_4 z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (zmodDef_48 _ hPc) h_step_hyp_48188
  exact sub_eq_zero.mp hgf.2

end Arithmetic2.CoreArithmeticNs3454
