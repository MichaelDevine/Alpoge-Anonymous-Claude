module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq10
public import Proofs.Derivation.DerivationMatrixDet39
public import Proofs.LocalRing.LocalRingRingHomAlgHomMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660.AuxNs3507
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs5351

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ}
    (h : aux_sym_9536 g y a) (hg : g ≤ g') : aux_sym_9536 g' y a := by
  obtain ⟨H, hH, ⟨h₁, h₂⟩, hz⟩ := h
  exact ⟨H, hH, ⟨h₁.trans hg, h₂.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem aeval_lem_22 {σ K : Type} [Field K] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) (x : σ → K) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have aux_sym_8921 := hp (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ s.support, s i = d := by
    rw [← aux_sym_8921]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hd]
  ring

theorem aeval_eq_lem_22 (P : Pair) (b : Fin (P.M + 1)) (j : Fin P.r) :
    aeval (fun i => P.x i / P.x b) (P.g j) = (P.x b)⁻¹ ^ P.deg j * aeval P.x (P.g j) := by
  rw [← aeval_lem_22 (P.homogeneous j)]
  simp only [div_eq_inv_mul]

theorem aux_lem_26012 (P : Pair) {g : ℕ} (hg : 1 ≤ g) (i b : Fin (P.M + 1)) :
    AuxNs6360 g P.x (P.x i / P.x b) := by
  have hX : ∀ l : Fin (P.M + 1), aux_sym_388 g (X l : MvPolynomial (Fin (P.M + 1)) ℤ) := fun l =>
    ⟨by simpa using hg, by simp [support_X, coeff_X, Nat.one_le_two_pow]⟩
  exact ⟨X i, X b, hX i, hX b, by simpa using P.x_ne b, by simp [mul_div_cancel₀ _ (P.x_ne b)]⟩

theorem aeval_lem_77 (P : Pair) {g : ℕ} (b : Fin (P.M + 1)) {j : Fin P.r}
    (hj : aux_sym_388 g (P.g j)) (aux_sym_8036 : aeval P.x (P.g j) ≠ 0) :
    AuxNs6360 g P.x (aeval (fun i => P.x i / P.x b) (P.g j)) := by
  have aux_sym_8921 : P.deg j ≤ g := by
    rw [← (P.homogeneous j).totalDegree fun h => aux_sym_8036 (by simp [h])]
    exact hj.1
  refine ⟨P.g j, X b ^ P.deg j, hj, ⟨by simpa using aux_sym_8921, ?_⟩,
    by simpa using pow_ne_zero _ (P.x_ne b), ?_⟩
  · simp [X_pow_eq_monomial, support_monomial, Nat.one_le_two_pow]
  · rw [aeval_eq_lem_22, map_pow, aeval_X, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (P.x_ne b)), one_mul]

theorem aux_mem_lem_1161 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G)
    (alg : auxDef_4300 G) (unit : derivationCardDef_2 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    (q : PrimeSpectrum (P.aux_sym_7565 b))
    (hq : ∀ s : P.aux_sym_7565 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1)
    (v : Fin P.n → P.K) (aux_sym_6589 : P.aux_sym_10671 v ≠ 0)
    (hbound : ∀ i a, aux_sym_9536 (G (G (G g))) (P.x ∘ T) a → derivationSumDef_12 P v i a / a ∈ O)
    (w : Fin P.n → P.K) (hw : ∀ l, P.aevalDef_2 b q (w l)) :
    P.aux_sym_10671 w / P.aux_sym_10671 v ∈ O := by
  classical
  let φ : P.K →ₐ[ℚ] AlgebraicClosure P.K := IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)
  obtain ⟨O', h_step_27837⟩ := alg_hom_iff_lem_67 O
  have h_step_39657 := alg_hom_lem_182 hP
  let E : AuxNs1828 := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, h_step_39657.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  let E₀ : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  obtain ⟨j₀, aux_sym_1391⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hn : P.n ≤ g := by
    have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
    have := Fintype.card_le_of_injective T hinj
    simp only [Fintype.card_fin] at this
    omega
  have hg₁ : g ≤ G g := (hG.aux_sym_117 g).le
  have hg₂ : G g ≤ G (G g) := hG.1 hg₁
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, h_step_27837]
    exact hQ q
  have hsize : ∀ a, AuxNs6360 g P.x a → aux_sym_9536 (G g) E.y (algebraMap P.K _ a) := fun a ha =>
    (alg_hom_iff_lem_59 _ _ _).2 ((aux_sym_8186.2.1 E₀ g (Fin (P.M + 1))).1 P.x a hP.2.2.1 ha)
  have aux_sym_10797 : E.AuxStruct302 (G (G g)) (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (alg_hom_iff_lem_59 _ _ _).2 (aux_sym_10705 (hP.2.2.1 l) (hg₁.trans hg₂))
  let A : Set E.K := Set.range fun i => algebraMap P.K _ (P.x i / P.x b)
  let h₀ : P.K := aeval (fun i => P.x i / P.x b) (P.g j₀)
  have hA : ∀ c ∈ P.aux_sym_7565 b, algebraMap P.K E.K c ∈ Algebra.adjoin ℚ A := by
    intro c hc
    have : Algebra.adjoin ℚ A = (P.aux_sym_7565 b).map φ := by
      rw [Pair.aux_sym_7565, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [this]
    exact Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hh₀ : h₀ ∈ P.aux_sym_7565 b := by
    change aeval _ (P.g j₀) ∈ _
    induction P.g j₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p p' hp hp' => simp only [map_add]; exact add_mem hp hp'
    | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h_step_17840 : ∀ a ∈ insert (algebraMap P.K E.K h₀) A, aux_sym_9536 (G g) E.y a ∧ a ∈ O' := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact ⟨hsize _ (aeval_lem_77 P b (hP.2.2.2 j₀) aux_sym_1391),
        (h_step_27837 _).2 (aux_mem_lem_2145 P O b hQ hx hh₀)⟩
    · exact ⟨hsize _ (aux_lem_26012 P (by omega) i b), (h_step_27837 _).2 (hx i)⟩
  have aux_sym_8036 : algebraMap P.K E.K h₀ ≠ 0 := by
    rw [ne_eq, map_eq_zero, show h₀ = _ from aeval_eq_lem_22 P b j₀]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (P.x_ne b))) aux_sym_1391
  have key : ∀ l i, derivationSumDef_12 P v i (w l) / w l ∈ O := by
    intro l i
    obtain ⟨D, hD⟩ := derivation_alg_hom_eq_lem_2 (derivationSumDef_12 P v i)
    have h_step_1611 : derivationDef_5 E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G (G (G g))) := by
      intro a ha hs
      obtain ⟨a₀, rfl⟩ := alg_hom_eq_lem_128 P ha
      refine ⟨?_, fun h => h.elim⟩
      rw [hD, ← map_div₀, O'.valuation_le_one_iff, h_step_27837]
      exact hbound i a₀ ((alg_hom_iff_lem_59 _ _ _).1 hs)
    have hB₂ : derivationDef_5 E O' False D Set.univ (G (G g)) := fun a _ ha =>
      alg E O' (G (G g)) (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' aux_sym_10797 False D h_step_1611 a
        (aux_lem_23924 P a) ha
    obtain ⟨N, ⟨s, hs, h_step_12413⟩, ⟨s', hs', h_step_32980⟩⟩ := (hw l).2 j₀
    have hu := unit E O' (G g) A (algebraMap P.K E.K h₀) (algebraMap P.K E.K (w l))
      (algebraMap P.K E.K s) (algebraMap P.K E.K s') N D hQ' h_step_39657
      (by simp only [E, Fintype.card_fin]; omega) h_step_17840 aux_sym_8036
      (alg_hom_eq_lem_271 h_step_27837 (hq s hs))
      (alg_hom_eq_lem_271 h_step_27837 (hq s' hs')) ?_ hB₂
    · rwa [hD, ← map_div₀, h_step_27837] at hu
    · rintro a (rfl | rfl | rfl | rfl)
      · exact hA _ s.2
      · exact hA _ s'.2
      · rw [← map_pow, ← map_mul, ← map_mul]
        exact hA _ h_step_12413
      · rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
        exact hA _ h_step_32980
  rw [matrix_det_eq_lem_70 P v aux_sym_6589 w, mul_div_assoc, div_self aux_sym_6589, mul_one]
  let B : Matrix (Fin P.n) (Fin P.n) O := Matrix.of fun l i => ⟨_, key l i⟩
  have hB : (Matrix.of fun l i => derivationSumDef_12 P v i (w l) / w l) = O.subtype.mapMatrix B := by
    ext l i
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end aux_sym_5167.AuxNs2660.AuxNs3507
