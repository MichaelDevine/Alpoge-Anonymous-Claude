import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.CombinatoricsGraph.ConvexMeasureNs2090CardFrequentlyFinrank

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CombinatoricsGraphNs804
open CoreArithmeticNs1418 CoreArithmeticNs1418.ConvexMeasureNs2090 MatrixLinearNs610.K MatrixLinearNs610.K.CoreArithmeticNs1292 MatrixLinearNs610.K.CombinatoricsGraphNs926 MatrixLinearNs610.K.MatrixLinearNs2240 MatrixLinearNs610.K.CoreArithmeticNs2598 MatrixLinearNs610.K.MatrixLinearNs2344 Set Module Function Filter Topology
open MatrixLinearNs2726 (CoreArithmeticNs2252 W pull CoreArithmeticNs3798)

theorem combinatorics_graph_eq_lem_3578 {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (φ : Y → X) (e : ℕ) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, MatrixLinearNs2040 D e fun y => g (φ y)) {d : ℕ} {f : X → ℝ} (h : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 D (e * d) fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ a b => exact .add a b
  | mul _ _ a b => rw [mul_add]; exact .mul a b
  | mono h _ a => exact .mono (Nat.mul_le_mul_left e h) a
  | congr h _ a => exact .congr (fun y hy => h _ (hU hy)) a

theorem combinatorics_graph_prop_lem_772 {X κ V : Type} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] {C : CoreArithmeticNs812 X} {d : ℕ} {F : X → κ → V}
    (h : ∀ i, IsCoreArithmeticEqPred2632 C d fun x => F x i) : IsCoreArithmeticEqPred2632 C d F := fun l => by
  classical
  refine .congr (fun p _ => ?_) (sum_mem_lem_332 Finset.univ fun w => h w (l.comp (.single ℝ (fun _ => V) w)))
  rw [← ContinuousLinearMap.sum_comp_single (L := l)]

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]

theorem artin_galois_exists_of_submodule_lem (hd : finrank ℝ X = finrank ℝ V) {Ψ : X × ℝ → V} (hΨ : ∀ x, ContDiffAt ℝ 1 Ψ (x, 0)) {p : X × ℝ → Prop}
    (hp : ∀ x, ∀ᶠ y in 𝓝 ((x, 0) : X × ℝ), p y) (P : Finset X)
    (hP : ∀ x ∈ P, Ψ (x, 0) = 0 ∧ Injective (fderiv ℝ (fun x => Ψ (x, 0)) x)) :
    ∃ q > 0, ∃ Z : Finset X, P.card ≤ Z.card ∧ ∀ x ∈ Z, (∀ᶠ y in 𝓝 x, p (y, q)) ∧ Ψ (x, q) = 0 ∧
      Injective (fderiv ℝ (fun x => Ψ (x, q)) x) := by
  classical
  let U := interior {y | p y ∧ ContDiffAt ℝ 1 Ψ y}
  have iff : ∀ x q, ContDiffAt ℝ 1 Ψ (x, q) → (Injective (fderiv ℝ (fun y : X × ℝ => (Ψ y, y.2)) (x, q)) ↔
      Injective (fderiv ℝ (fun x => Ψ (x, q)) x)) := fun x q h => by
    have d := (h.differentiableAt one_ne_zero).hasFDerivAt
    rw [(d.prodMk hasFDerivAt_snd).fderiv, HasFDerivAt.fderiv (f := fun x => Ψ (x, q))
      (d.comp x (hasFDerivAt_prodMk_left x q)), injective_iff_map_eq_zero, injective_iff_map_eq_zero]
    refine ⟨fun k ξ e => congrArg Prod.fst (k (ξ, 0) (Prod.ext e rfl)), fun k ζ e => ?_⟩
    have e2 : ζ.2 = 0 := congrArg Prod.snd e
    have matrix_linear_eq_lem_9940 : ζ = (ζ.1, 0) := Prod.ext rfl e2
    exact Prod.ext (k ζ.1 ((congrArg (fderiv ℝ Ψ (x, q)) matrix_linear_eq_lem_9940.symm).trans (congrArg Prod.fst e))) e2
  have op := convex_measure_eq_of_finrank_lem (N := P.card) (U := U) (Φ := fun y : X × ℝ => (Ψ y, y.2)) (by simp [hd]) isOpen_interior
    fun y hy => ((interior_subset hy).2.prodMk contDiffAt_snd).contDiffWithinAt
  have m : ((0, 0) : V × ℝ) ∈ IsClosedSchemeExistsPred U (fun y : X × ℝ => (Ψ y, y.2)) P.card :=
    ⟨P.image fun x => (x, 0), (Finset.card_image_of_injective P (Prod.mk_left_injective 0)).ge,
      Finset.forall_mem_image.2 fun x hx => ⟨⟨mem_interior_iff_mem_nhds.2 ((hp x).and ((hΨ x).eventually (by simp))),
        (iff x 0 (hΨ x)).2 (hP x hx).2⟩, Prod.ext (hP x hx).1 rfl⟩⟩
  obtain ⟨q, ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, q0⟩ := ((((Continuous.prodMk_right (0 : V)).tendsto (0 : ℝ)).eventually
    (op.mem_nhds m)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  have e : ∀ y ∈ Z, y = (y.1, q) := fun y hy => Prod.ext rfl (Prod.ext_iff.1 (matrix_linear_ne_zero_lem_38 y hy).2).2
  refine ⟨q, q0, Z.image Prod.fst, matrix_linear_mem_lem_1776.trans (Finset.card_image_of_injOn fun a ha b hb h => by
    rw [e a ha, e b hb, h]).ge, Finset.forall_mem_image.2 fun y hy => ?_⟩
  have k := matrix_linear_ne_zero_lem_38 y hy
  rw [e y hy] at k
  exact ⟨((Continuous.prodMk_left q).tendsto y.1).eventually (mem_of_superset (mem_interior_iff_mem_nhds.1 k.1.1)
    fun _ h => h.1), (Prod.ext_iff.1 k.2).1, (iff _ _ (interior_subset k.1.1).2).1 k.1.2⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
theorem matrixLinearDef_496 {Y A B Λ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (π : Y →L[ℝ] X) (σ : Y →L[ℝ] Λ)
    (h0 : ∀ ζ, π ζ = 0 → σ ζ = 0 → ζ = 0) {F : X × A → V} (hF : Differentiable ℝ F) {g : B → A} {τ : Λ → B} {u : X → B}
    {y : Y} (e : τ (σ y) = u (π y)) (hg : DifferentiableAt ℝ g (τ (σ y))) {τ' : Λ →L[ℝ] B} (hτ : HasFDerivAt τ τ' (σ y))
    (hu : DifferentiableAt ℝ u (π y)) (core_arithmetic_le_lem_4728 : ∀ ξ, τ' ξ = 0 → ξ = 0)
    (core_arithmetic_le_lem_2850 : Injective (fderiv ℝ (fun x => F (x, g (u x))) (π y))) :
    Injective (fderiv ℝ (fun y => (F (π y, g (τ (σ y))), τ (σ y) - u (π y))) y) := by
  have a := hτ.comp y σ.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g (τ (σ y))) (u (π y)) := e ▸ hg.hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F (π y, g (τ (σ y)))) (π y, g (u (π y))) := e ▸ (hF _).hasFDerivAt
  rw [HasFDerivAt.fderiv (f := fun x => F (x, g (u x)))
    (hF'.comp (π y) ((hasFDerivAt_id (π y)).prodMk (hg'.comp (π y) hu.hasFDerivAt))), injective_iff_map_eq_zero] at core_arithmetic_le_lem_2850
  rw [HasFDerivAt.fderiv (f := fun y => (F (π y, g (τ (σ y))), τ (σ y) - u (π y)))
    (((hF (π y, g (τ (σ y)))).hasFDerivAt.comp y (π.hasFDerivAt.prodMk (hg.hasFDerivAt.comp y a))).prodMk
      (a.sub (hu.hasFDerivAt.comp y π.hasFDerivAt))), injective_iff_map_eq_zero]
  intro ζ k
  have linear_recurrence_eq_lem_500 : τ' (σ ζ) = fderiv ℝ u (π y) (π ζ) := sub_eq_zero.1 (Prod.ext_iff.1 k).2
  have linear_recurrence_eq_lem_486 : fderiv ℝ F (π y, g (τ (σ y))) (π ζ, fderiv ℝ g (τ (σ y)) (τ' (σ ζ))) = 0 := (Prod.ext_iff.1 k).1
  rw [linear_recurrence_eq_lem_500] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 := core_arithmetic_le_lem_2850 (π ζ) linear_recurrence_eq_lem_486
  exact h0 ζ linear_recurrence_eq_lem_320 (core_arithmetic_le_lem_4728 _ (by rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, map_zero]))
end

variable {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] {L : List (CoreArithmeticNs2252 Λ)} {c b : ℕ}

theorem combinatorics_graph_eq_lem_4004 {m : ℕ} (hb : 16 ≤ b) (h : CardStruct90 L c b) (hm : m ≤ b) (e₀ : Fin m × Λ ↪ I) : CardStruct90 (core_arithmetic_eq_of_prime_lem_4 e₀ L) (c + 1) b := by
  intro κ _ _ n e S H P h1 h2 h3 hH hP
  have a := matrix_linear_le_lem_512 (hb.trans h1)
  have s : S * S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have s' : S ≤ S * S := by nlinarith
  refine (h κ (n * m) (((finProdFinEquiv.symm.prodCongr (Equiv.refl Λ)).trans (Equiv.prodAssoc _ _ _)).toEmbedding.trans
    (((Embedding.refl _).prodMap e₀).trans e)) (2 ^ S) H P (by omega) (by omega)
    ((Nat.mul_le_mul h3 (hm.trans h1)).trans (by omega)) (fun i => submodule_abs_mem_lem_28 _ (by omega) (matrix_linear_mem_lem_2038 (fun u hu => ?_) (hH i)))
    hP).trans (witt_subspace_eq_lem_1726 c 1 S).le
  obtain ⟨i, _, h', rfl⟩ := matrix_linear_iff_lem_616.1 hu
  obtain ⟨k, f, hf, rfl⟩ := matrix_linear_iff_lem_616.1 h'
  exact matrix_linear_iff_lem_616.2 ⟨finProdFinEquiv (i, k), f, hf, funext fun x => congrArg f (funext fun j => by simp)⟩

omit [DecidableEq I] in
theorem combinatorics_graph_mem_lem_212 : ∀ u ∈ complexAnalyticDef_34 I, CoreArithmeticNs3798 u := by
  intro u hu k
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hu
  have p : ∀ x : I → ℝ, 0 < 1 + x l * x l := fun x => by nlinarith [mul_self_nonneg (x l)]
  exact ((contDiff_const.add ((contDiff_apply ℝ ℝ l).mul (contDiff_apply ℝ ℝ l))).sqrt fun x => (p x).ne').inv
    fun x => (Real.sqrt_pos.2 (p x)).ne'

theorem combinatorics_graph_prop_of_card_lem_36 (hb : 16 ≤ b) (h : CardStruct90 L c b) (hL : ∀ u ∈ L, CoreArithmeticNs3798 u) (hI : Fintype.card I ≤ b) (e : I → Λ) :
    CardStruct90 (L ++ (complexAnalyticDef_34 I).map (pull e)) (c + 1) b := by
  have p : ∀ s : ℝ, 0 < 1 + s * s := fun s => by nlinarith [mul_self_nonneg s]
  have cont_eq_lem_72 := matrix_linear_eq_lem_9220 Λ L
  refine combinatorics_graph_eq_lem_1192 Λ L _ c b I (fun l x => ((√(1 + x (e l) * x (e l)))⁻¹ : ℝ))
    (fun l k x => (if k = 2 then 1 else 0) * ((1 + x (e l) * x (e l) : ℝ) : ℂ) + if k = 0 then -1 else 0) hb h hL hI
    (fun l k => Complex.ofRealCLM.contDiff.comp (combinatorics_graph_mem_lem_212 _ (List.mem_map.2 ⟨e l, by simp, rfl⟩) k)) (fun l k => ?_)
    (fun l x => ?_) (fun l => (dense_univ).mono fun x _ => ?_) fun u hu => ?_
  · have x1 : MatrixLinearNs2040 (absDef_460 L) 1 fun x => x (e l) := .gen (Or.inl ⟨e l, rfl⟩)
    have core_arithmetic_le_lem_5742 := (cont_eq_lem_72 2 0 0 0).2.1 _ (submodule_abs_mem_lem_2 (.add (.mono (Nat.zero_le _) (.const 1)) (.mul x1 x1)))
    exact ((cont_eq_lem_72 b 0 _ _).2.2.1 (((cont_eq_lem_72 _ b _ 0).2.2.1 (((cont_eq_lem_72 0 2 _ _).2.2.1 ((cont_eq_lem_72 0 0 0 0).1 _)).2.2.1 core_arithmetic_le_lem_5742)).1
      (by omega))).2.1 ((cont_eq_lem_72 b 0 0 0).1 _)
  · have : ((1 + x (e l) * x (e l) : ℝ) : ℂ) * ((√(1 + x (e l) * x (e l)))⁻¹ : ℝ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, Real.sq_sqrt (p _).le, mul_inv_cancel₀ (p _).ne']; rfl
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_range,
      if_pos (show 2 < b + 1 by omega), if_pos (show 0 < b + 1 by omega), this, pow_zero, mul_one, add_neg_cancel]
  · rw [mem_setOf_eq, Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) fun hk => absurd (Finset.mem_range.2 (by omega)) hk]
    rw [if_pos rfl, if_neg (by norm_num), add_zero, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (p _).ne'))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (p _)).ne')))
  · rcases List.mem_append.1 hu with hu | hu
    · exact .inl hu
    obtain ⟨_, h', rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h'
    exact .inr ⟨l, .inl rfl⟩

theorem convexMeasureDef_2 : CombinatoricsGraphNs804 := by
  intro I Λ N B ν _ _ _ _ _ _ _ L L' c b T Y f φ Φ hb h hL hI hN hΛ hB hT h_step_hyp_49034 hY hf hφ hΦ ev hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  let ε := Fintype.equivFin N
  let e₀ : Fin (Fintype.card N) × Λ ↪ I ⊕ N × Λ := (ε.symm.prodCongr (Equiv.refl Λ)).toEmbedding.trans .inr
  have s0 := matrix_linear_mem_lem_2400 e₀ hL
  have linear_recurrence_eq_lem_486 := combinatorics_graph_prop_of_card_lem_36 hb (combinatorics_graph_eq_lem_4004 hb h hN e₀) s0 hI Sum.inl
  have s1 : ∀ u ∈ core_arithmetic_eq_of_prime_lem_4 e₀ L ++ (complexAnalyticDef_34 I).map (pull Sum.inl), CoreArithmeticNs3798 u := fun u hu => (List.mem_append.1 hu).elim (s0 u) fun hu k => by
    obtain ⟨u, h', rfl⟩ := List.mem_map.1 hu
    exact (combinatorics_graph_mem_lem_212 u h' k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  let e₁ : Fin n × (I ⊕ N × Λ) ↪ κ ⊕ Fin n × N × Λ := (Equiv.prodSumDistrib _ _ _).toEmbedding.trans (e.sumMap (.refl _))
  have matrix_linear_le_lem_2338 := abs_mem_lem_68 (matrix_linear_mem_lem_2400 e₁ s1)
  have sc := abs_mem_lem_68 (matrix_linear_mem_lem_2400 e (combinatorics_graph_mem_lem_212 (I := I)))
  have card_le_of_mvpoly_poly_lem_20 := matrix_linear_eq_lem_3104 linear_recurrence_eq_lem_486 s1 e₁ h1 h3 (2 ^ S) PUnit
  have m1 : ∀ {d} {u : (κ → ℝ) → ℝ}, MatrixLinearNs2040 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e (complexAnalyticDef_34 I))) d u →
      MatrixLinearNs2040 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e₁ (core_arithmetic_eq_of_prime_lem_4 e₀ L ++ (complexAnalyticDef_34 I).map (pull Sum.inl)))) d fun y => u (y ∘ .inl) := fun hu =>
    combinatorics_graph_eq_lem_1116 (C := absDef_460 _) (D := absDef_460 _) _ (fun _ _ => trivial) (by
      rintro _ (⟨j, rfl⟩ | u)
      · exact Or.inl ⟨.inl j, rfl⟩
      obtain ⟨i, u, hu, rfl⟩ := matrix_linear_iff_lem_616.1 u
      exact Or.inr (matrix_linear_iff_lem_616.2 ⟨i, _, List.mem_append_right _ (List.mem_map_of_mem hu), rfl⟩)) hu
  have log_sum_prod_exists_lem : ∀ (w : Fin n × N) {u : polynomialRingsDef_1176 Λ}, CoreArithmeticNs2090 L b u → IsCoreArithmeticEqPred2632 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e₁ (core_arithmetic_eq_of_prime_lem_4 e₀ L ++ (complexAnalyticDef_34 I).map (pull Sum.inl)))) b
      fun y => u (y ∘ fun l => .inr (w.1, w.2, l)) := fun w u hu l =>
    combinatorics_graph_eq_lem_1116 (C := absDef_460 L) (D := absDef_460 _) _ (fun _ _ => trivial) (by
      rintro f' (⟨j, rfl⟩ | u)
      · exact Or.inl ⟨_, rfl⟩
      exact Or.inr (matrix_linear_iff_lem_616.2 ⟨w.1, _, List.mem_append_left _ (matrix_linear_iff_lem_616.2 ⟨ε w.2, _, u, rfl⟩),
        funext fun x => congrArg f' (funext fun j =>
          congrArg (fun k => x (.inr (w.1, k, j))) (ε.symm_apply_apply w.2))⟩)) (matrix_linear_iff_lem_864.1 hu l)
  have hU : ∀ y, y ∈ (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e₁ (core_arithmetic_eq_of_prime_lem_4 e₀ L ++ (complexAnalyticDef_34 I).map (pull Sum.inl)))).U := fun _ => trivial
  generalize absDef_460 (core_arithmetic_eq_of_prime_lem_4 e₁ (core_arithmetic_eq_of_prime_lem_4 e₀ L ++ (complexAnalyticDef_34 I).map (pull Sum.inl))) = C at matrix_linear_le_lem_2338 card_le_of_mvpoly_poly_lem_20 m1 log_sum_prod_exists_lem hU
  obtain ⟨F, f1, -, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_eq_lem_5486 hE combinatorics_graph_mem_lem_212 hφ e (fun x (w : Fin n × N × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  have cF : ContDiff ℝ 1 F := contDiffOn_univ.1 ((matrix_linear_prop_lem_1638 (abs_eq_lem_1166 sc) f1).mono fun _ _ => ⟨trivial, trivial⟩)
  have pr : ∀ i, ContDiff ℝ 1 fun p : (κ → ℝ) × ℝ => (p.1 ∘ fun j => e (i, j), p.2) := fun i =>
    (contDiff_pi.2 fun j => (contDiff_apply ℝ ℝ _).comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨q, q0, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := artin_galois_exists_of_submodule_lem rfl
    (Ψ := fun p => F (p.1, fun w : Fin n × N × ν => Φ w.2 (p.1 ∘ fun j => e (w.1, j), p.2)))
    (fun x => cF.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_pi.2 fun w =>
      (hΦ w.2 _).1.comp (x, 0) (pr w.1).contDiffAt)))
    (fun x => eventually_all.2 fun i => ((pr i).continuous.tendsto (x, 0)).eventually (ev _)) P fun x hx => by
      simp only [(hΦ _ _).2]; exact ⟨(linear_recurrence_eq_lem_228 x hx).2, (linear_recurrence_eq_lem_228 x hx).1.2⟩
  choose! t ht using fun x hx (w : Fin n × N) => ((matrix_linear_ne_zero_lem_38 x hx).1.self_of_nhds w.1 q0 w.2).1
  have a := matrix_linear_le_lem_512 (hb.trans h1)
  have s : S * (S * S) + S * S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, Nat.mul_le_mul_right (S * S) (show 16 * S ≤ S * S by nlinarith),
      Nat.mul_le_mul_right (S * S) (show 1 ≤ S by omega)]
  have s' : S ≤ S * S := by nlinarith
  have s'' : b * S ≤ S * S := Nat.mul_le_mul_right S h1
  have deriv_coeff_nat_deg_le_lem_2 : Differentiable ℝ T := fun t => diff_prop_lem_26 matrix_linear_eq_lem_2720 (abs_mem_lem_68 hL) (combinatorics_graph_prop_lem_772 fun j => matrix_linear_iff_lem_864.1 (hT j)) trivial
  have polynomial_rings_eq_lem_6492 : IsCoreArithmeticEqPred2632 (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e (complexAnalyticDef_34 I))) b fun x (w : Fin n × N) => Y q w.2 (x ∘ fun j => e (w.1, j)) :=
    combinatorics_graph_prop_lem_772 fun w => combinatorics_graph_prop_lem_772 fun j => matrix_linear_eq_lem_13096 e w.1 (hY q w.2 j)
  let π : ((κ ⊕ Fin n × N × Λ → ℝ) × PUnit) →L[ℝ] κ → ℝ :=
    (ContinuousLinearMap.pi fun i => .proj (Sum.inl i)).comp (.fst ℝ _ _)
  let σ : ((κ ⊕ Fin n × N × Λ → ℝ) × PUnit) →L[ℝ] Fin n × N → Λ → ℝ :=
    (ContinuousLinearMap.pi fun w => .pi fun l => .proj (Sum.inr (w.1, w.2, l))).comp (.fst ℝ _ _)
  let g : (Fin n × N → B → ℂ) → Fin n × N × ν → ℂ := fun β w => f q w.2.2 (β (w.1, w.2.1))
  refine (matrix_linear_mem_lem_1776.trans (Finset.card_image_of_injective Z (f := fun x => ((Sum.elim x fun w => t x (w.1, w.2.1) w.2.2, ⟨⟩) :
    (κ ⊕ Fin n × N × Λ → ℝ) × PUnit)) fun _ _ e => congrArg π e).ge).trans ((card_le_of_mvpoly_poly_lem_20 ?_ _
      (fun y => (F (π y, g fun w => T (σ y w)), (fun w => T (σ y w)) - fun w => Y q w.2 (π y ∘ fun j => e (w.1, j))))
      (core_arithmetic_eq_lem_16082 (fun l => ?_) fun l => ?_) _ (Finset.forall_mem_image.2 fun x hx => ?_)).trans ?_)
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hN.trans h1) (hΛ.trans h1))
    simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_zero_of_subsingleton]
    omega
  · refine .mono (show b * S ≤ 2 ^ S by omega) (combinatorics_graph_eq_lem_1230 (C := C) (f := fun y : κ ⊕ Fin n × N × Λ → ℝ => l (F (y ∘ .inl,
      g fun w => T (y ∘ fun l => .inr (w.1, w.2, l))))) (combinatorics_graph_eq_lem_3578 (C := (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e (complexAnalyticDef_34 I))).ext _) (D := C)
        (fun y : κ ⊕ Fin n × N × Λ → ℝ => (y ∘ .inl, g fun w => T (y ∘ fun l => .inr (w.1, w.2, l)))) b (fun _ _ => ⟨trivial, trivial⟩) ?_ (f1 l)))
    rintro _ (⟨u, hu, rfl⟩ | ⟨l, rfl⟩)
    · exact .mono (show 1 ≤ b by omega) (m1 (.gen hu))
    · exact combinatorics_graph_prop_lem_772 (fun w : Fin n × N × ν => log_sum_prod_exists_lem (w.1, w.2.1) (hf q w.2.2).1) l
  · exact .mono (show b ≤ 2 ^ S by omega) (.congr (fun y _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (combinatorics_graph_eq_lem_1230 (combinatorics_graph_prop_lem_772 (fun w : Fin n × N => combinatorics_graph_prop_lem_772 fun j => log_sum_prod_exists_lem w (hT j)) l)) (combinatorics_graph_eq_lem_1230 (m1 (polynomial_rings_eq_lem_6492 (-l))))))
  · have e1 : (fun w => T (t x w)) = fun w : Fin n × N => Y q w.2 (x ∘ fun j => e (w.1, j)) := funext (ht x hx)
    have e2 : (fun x => F (x, g fun w => Y q w.2 (x ∘ fun j => e (w.1, j)))) =ᶠ[𝓝 x]
        fun x => F (x, fun w : Fin n × N × ν => Φ w.2 (x ∘ fun j => e (w.1, j), q)) :=
      (matrix_linear_ne_zero_lem_38 x hx).1.mono fun y hy => congrArg (fun u => F (y, u)) (funext fun w => ((hy w.1 q0 w.2.1).2 w.2.2).symm)
    refine ⟨⟨hU _, trivial⟩, Prod.ext ((congrArg (fun u => F (x, g u)) e1).trans (e2.self_of_nhds.trans (matrix_linear_ne_zero_lem_38 x hx).2.1))
      (sub_eq_zero.2 e1), finrank_bij_eq_of_inj_lem ?_ (matrixLinearDef_496 π σ (fun ζ a b => Prod.ext (funext ?_) rfl) (cF.differentiable one_ne_zero)
        (τ := fun s w => T (s w)) (u := fun x w => Y q w.2 (x ∘ fun j => e (w.1, j))) e1
        (differentiableAt_pi.2 fun w => DifferentiableAt.comp (g := f q w.2.2)
          (f := fun β : Fin n × N → B → ℂ => β (w.1, w.2.1)) _ ((hf q w.2.2).2 (t x (w.1, w.2.1))) (differentiableAt_apply _ _))
        (hasFDerivAt_pi.2 fun w => HasFDerivAt.comp (g := T) (f := fun s : Fin n × N → Λ → ℝ => s w) _
          (deriv_coeff_nat_deg_le_lem_2 (t x w)).hasFDerivAt (hasFDerivAt_apply w _))
        (diff_prop_lem_26 matrix_linear_eq_lem_2720 sc polynomial_rings_eq_lem_6492 trivial) (fun ξ k => funext fun w => (injective_iff_map_eq_zero _).1 (h_step_hyp_49034 (t x w)) (ξ w) (congrFun k w))
        (e2.fderiv_eq (𝕜 := ℝ) ▸ (matrix_linear_ne_zero_lem_38 x hx).2.2))⟩
    · simp only [finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, finrank_zero_of_subsingleton, hB]
      ring
    · rintro (i | w)
      exacts [congrFun a i, congrFun (congrFun b (w.1, w.2.1)) w.2.2]
  · exact (abs_le_lem_734 le_rfl (max_le le_rfl (by omega))).trans (witt_subspace_eq_lem_1726 (c + 1 + 1) 1 S).le

end ArtinGaloisNs298.C.CombinatoricsGraphNs804
