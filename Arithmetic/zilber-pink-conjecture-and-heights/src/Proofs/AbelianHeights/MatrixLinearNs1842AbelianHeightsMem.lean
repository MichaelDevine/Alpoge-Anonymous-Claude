import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.MatrixLinear.ArtinGaloisNs1838MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1842Mono
import Proofs.MatrixLinear.MatrixLinearNs1698SubmoduleExistsPred90
import Proofs.MatrixLinear.MatrixLinearNs1698ProdExistsMatrix
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem abelian_heights_mem_lem_114 (l : coreArithmeticDef_1042) {𝔲 : Sub r} {c : ℕ} (s : MatrixLinearNs466 (subsetEqualIndicator g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → MatrixLinearNs466 𝔩 N → MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ A ∈ subsetEqualIndicator g 𝔲, combinatoricsGraphDef_32 γ.1 * A * combinatoricsGraphDef_32 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.val_fld_346 g r).1 ℚ).1 _).1 ((l.val_fld_346 g r).2.2.1 γ hγ).1
    have := (((l.val_fld_346 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [PolynomialRingsNs660])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← matrix_eq_lem_772, mul_inv_cancel, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [matrixLinearDef_962]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have norm_sum_eq_lem_28 := matrix_linear_le_lem_2026 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (subsetEqualIndicator g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((subsetEqualIndicator g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (norm_sum_eq_lem_28 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (norm_sum_eq_lem_28 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : subsetEqualIndicator g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := subsetEqualIndicator g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end OptimalSubvarieties.MatrixLinearNs1842
end
namespace ArtinGaloisNs298.L
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1698
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs1702 MatrixLinearNs1586 CardStruct combinatorics_graph_mem_lem_360 injDef_100 CombinatoricsGraphNs978)
variable {g r : ℕ}

theorem abelian_heights_prop_of_abs_sum_lem {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (matrix_linear_eq_lem_11546 : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (WittSubspaceWeightNs10 : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {val_fld_6330 : ℂ} (t0 : val_fld_6330 ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / val_fld_6330) ^ z i := by
  classical
  have witt_subspace_eq_lem_336 : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have h_le_hyp_9986 : (1 : ℤ) ≤ N := by exact_mod_cast WittSubspaceWeightNs10
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have polynomial_rings_not_lem_24 := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have card_le_of_mvpoly_poly_lem_20 : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_11546 (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [WittSubspaceWeightNs10]⟩
      · exact ⟨by simp, fun i' => by simp [WittSubspaceWeightNs10]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [WittSubspaceWeightNs10],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (card_le_of_mvpoly_poly_lem_20 _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have log_sum_prod_exists_lem : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => polynomial_rings_not_lem_24 l (y.1 ▸ y.2)
        simp [m1, log_sum_prod_exists_lem]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, witt_subspace_eq_lem_336, w ▸ y]
          · simp [w])⟩
  clear matrix_linear_eq_lem_11546 card_le_of_mvpoly_poly_lem_20 ne n1 polynomial_rings_not_lem_24 hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using polynomial_rings_le_lem_1128 (.inl i)
  have matrix_linear_mem_lem_1776 : ∑ i, z i = 0 := by simpa using polynomial_rings_le_lem_1128 (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, abs_sum_prod_ne_zero_lem t0, matrix_linear_mem_lem_1776, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases sumDef_200 : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ sumDef_200)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [sumDef_200, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := polynomial_rings_le_lem_1128 (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [abs_sum_prod_ne_zero_lem sumDef_200, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem abelian_heights_exists_of_bij_lem {M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {s : Finset (CombinatoricsGraphNs978 r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => injDef_100 S.1 m.1)
    (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (k : tensorLiouvilleDef_74 g r M) : ∃ (q₀ : ℕ) (β β' : tensorLiouvilleDef_74 g r M →₀ ℕ), 0 < q₀ ∧ IsDegMemPred 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := prod_exists_of_matrix_lem (of fun (m : s) (_ : Unit) => suppCoeffDef k.1 ⬝ᵥ (e m).1 *ᵥ suppCoeffDef k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (suppCoeffDef k.1 ⬝ᵥ (e m).1 *ᵥ suppCoeffDef k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (suppCoeffDef k.1 ⬝ᵥ (e m).1 *ᵥ suppCoeffDef k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (tensorLiouvilleDef_74 g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, injDef_100 S m.1 • e m).1 *ᵥ v = ∑ m : s, injDef_100 S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have complexAnalyticDef_42 : (⟨S, hS⟩ : 𝔲) = ∑ m : s, injDef_100 S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (injDef_100 S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← complexAnalyticDef_42] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (suppCoeffDef none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (suppCoeffDef k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem finrank_card_le_lem_38 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : AlgClosureLoc10, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 matrix_linear_exists_lem_1364 m using h
  choose S c idealDef_180 using fun i => InjMvpolyPolyStruct (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := linear_recurrence_eq_lem_6 k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => idealDef_180 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (matrix_linear_exists_lem_1364 i)
theorem sum_prod_le_lem_48 (h0 : CardStruct) (k : AlgClosureLoc10) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    IsAbsMvpolyPolyEqZeroPred (∏ i ∈ s, x i) ≤ ∑ i ∈ s, IsAbsMvpolyPolyEqZeroPred (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (log_height_ne_zero_lem_6 h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (polynomial_rings_eq_lem_5390 h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem abelian_heights_prop_of_finrank_lem_2 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (X : MatrixLinearNs748.Ext) (h0 : CardStruct) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046)
    (lc : ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
      ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ CoreArithmeticNs1418.E 40 R) : IsWittSubspaceExistsPred162 := by
  classical
  intro g M lv r 𝔲 D R ⟨scheme_eq_lem_284, hn, hα, sp⟩
  have hM : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := le_trans (Nat.le_add_left _ g) ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans scheme_eq_lem_284.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans scheme_eq_lem_284.2
  have ArtinGaloisNs1956 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, mvpoly_poly_le_of_submodule_lem⟩ := MatrixLinearNs1842.artin_galois_exists_lem_154 G l b
    (artinGaloisDef_1108 g M ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, matrix_linear_eq_lem_11546⟩ := ArtinGaloisNs1838.matrix_linear_eq_lem_9410 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R scheme_eq_lem_284
  have h_le_hyp_9428 := le_refl R
  have card_ne_zero_lem_14 := le_refl (CoreArithmeticNs1418.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, polynomialRingsDef_244⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (tensorLiouvilleDef_74 g r M)) +
    Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((((CoreArithmeticNs3538.const C).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow (CoreArithmeticNs1418.E 40 R)).add (CoreArithmeticNs3538.const R)).core_arithmetic_eq_zero_lem_8 (c' := CoreArithmeticNs1418.E 45 R) (by
    rw [← polynomialRingsDef_244, ← eB]; exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 44) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))))
  have M0 := lv.1
  generalize CoreArithmeticNs1418.E 40 R = c₁ at lc hc
  generalize CoreArithmeticNs1418.E 45 R = c₂ at complexAnalyticDef_134
  clear card_ne_zero_lem_14 be hR scheme_eq_lem_284 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, CombinatoricsGraphNs618, ⟨s, cc, hs, x0, x1⟩, -⟩ := mvpoly_poly_le_of_submodule_lem p pm
  clear mvpoly_poly_le_of_submodule_lem
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T CombinatoricsGraphNs618.1)
  have t0 := (log_height_le_lem_88 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : tensorLiouvilleDef_74 g r M → ℂ, ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have mvpolyPolyDef_720 : ∀ i, OptimalSubvarieties.prod_eq_lem_2 D.α (OptimalSubvarieties.co M T) i = OptimalSubvarieties.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [OptimalSubvarieties.prod_eq_lem_2, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, TensorLiouvilleNs16.θ, ← MatrixLinearNs1698.artin_galois_eq_lem_1958 ((D.sep p pm T CombinatoricsGraphNs618.1).2 ⟨1, one_mem _, T, CombinatoricsGraphNs618, (OptimalSubvarieties.core_arithmetic_eq_lem_248 T).symm⟩), IsMvpolyPolyCoeffNeZeroPred, mvpolyPolyDef_720, mvpolyPolyDef_720,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ IsAbsMvpolyPolyEqZeroPred (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := log_height_finrank_le_lem_48 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, abs_exists_lem_148, hβ⟩ := abelian_heights_exists_of_bij_lem hs cc j
    obtain ⟨γ, f, matrixLinearDef_936, hf⟩ := D.gen T CombinatoricsGraphNs618.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, abs_exists_lem_148⟩, ⟨abs_exists_lem_148.1.symm, fun S x => (abs_exists_lem_148.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := abelian_heights_prop_of_abs_sum_lem (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (matrix_linear_eq_lem_11546 ι R A a x).2) ArtinGaloisNs1956
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (mvpolyPolyDef_720 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => matrixLinearDef_936 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at polynomial_rings_le_lem_1128
    refine ⟨q, a1, a2, polynomial_rings_le_lem_1128 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [polynomial_rings_le_lem_1128]
    refine (sum_prod_le_lem_48 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [log_height_ne_zero_lem_6 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((combinatorics_graph_le_lem_2938 h0 y _).trans hh) (log_height_le_lem_66 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, abelianHeightsDef_568, injDef_44⟩ := finrank_card_le_lem_38 k (x := fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_ne_zero_lem_20 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := sum_exists_of_lin_indep_lem K
  have hU : ∀ j, IsAbsMvpolyPolyEqZeroPred (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_1076 h0 K (injDef_44 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (injDef_44 (some _)) (zpow_mem (injDef_44 (some _)) _)⟩)
    ⟨CombinatoricsGraphNs618.1, injDef_44 none, fun i => by rw [IsMvpolyPolyCoeffNeZeroPred, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, MatrixLinearNs1842.finrank_exists_lem_66 l D pm CombinatoricsGraphNs618 (MatrixLinearNs1842.abelian_heights_mem_lem_114 l (core_arithmetic_le_lem_5684 ((submodule_eq_lem_108 X D.symm).2 R sp)) _ N
    (MatrixLinearNs1842.matrix_linear_le_lem_1318 l MatrixLinearNs1842.submodule_mem_lem_300 CombinatoricsGraphNs618.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (log_height_le_lem_88 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) complexAnalyticDef_134))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast abelianHeightsDef_568.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have polynomial_rings_le_lem_1128 := Finset.sum_le_card_nsmul Finset.univ (fun i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => IsAbsMvpolyPolyEqZeroPred (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (polynomial_rings_eq_lem_5390 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (injDef_44 (some _))
      (zpow_mem (injDef_44 (some _)) _)).trans (by
      have := log_height_ne_zero_lem_6 h0 K (x := u i.2) (injDef_44 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at polynomial_rings_le_lem_1128
  rw [finrank_lt_lem_86 h0]
  have polynomial_rings_le_lem_1056 := polynomial_rings_le_lem_1128.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 polynomial_rings_le_lem_1056
  change _ + ∑ i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M, IsAbsMvpolyPolyEqZeroPred (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end ArtinGaloisNs298.L
