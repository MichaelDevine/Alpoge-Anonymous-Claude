import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs3976
open Filter Topology Function Set
section
variable {A Y I : Type} [TopologicalSpace A] [TopologicalSpace Y] [T2Space Y] [Finite I]
theorem abelian_heights_eventually_lem_10 {f g : A → Y} {a : A} (c : ContinuousAt f a) (c' : ContinuousAt g a) (n : f a ≠ g a) : ∀ᶠ b in 𝓝 a, f b ≠ g b :=
  (c.prodMk c').eventually (isClosed_diagonal.isOpen_compl.mem_nhds n)
theorem matrix_linear_le_of_matrix_lem_2 {f : A → Y} {r : A → I → Y} {a : A} {i : I} (c : ContinuousAt f a) (c' : ContinuousAt r a) (j : Injective (r a))
    (m : ∀ᶠ b in 𝓝 a, f b ∈ range (r b)) (e : r a i = f a) : ∀ᶠ b in 𝓝 a, r b i = f b := by
  filter_upwards [m, eventually_all.2 fun l => eventually_all.2 fun n : l ≠ i => abelian_heights_eventually_lem_10 (continuousAt_pi.1 c' l) c (e ▸ j.ne n)] with b ⟨l, p⟩ q
  rwa [show l = i from by_contra fun n => q l n p] at p
theorem polynomial_rings_iff_lem_290 {Z : A → Set Y} (h : ∀ a, ∃ r : A → I → Y, ∀ᶠ b in 𝓝 a, ContinuousAt r b ∧ Injective (r b) ∧ Z b = range (r b)) :
    IsCoveringMap fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1 := fun a => by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨r, hr⟩ := h a
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 hr
  choose primeDef_258 hx using fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => (u _ e.2).2.2.le e.1.2
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I) ⟨inferInstance, U, m, o, o.preimage (by fun_prop),
    ⟨⟨fun e => (⟨_, e.2⟩, primeDef_258 e), fun q => ⟨⟨(q.1, r q.1 q.2), (u _ q.1.2).2.2.ge ⟨_, rfl⟩⟩, q.1.2⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext rfl (hx e))), fun q => Prod.ext rfl ((u _ q.1.2).2.1 (hx ⟨⟨(q.1, r q.1 q.2), _⟩, q.1.2⟩))⟩,
    Continuous.prodMk (by fun_prop) ((IsLocallyConstant.iff_eventually_eq _).2 fun e => ?_).continuous,
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_prod_of_discrete_right.2 fun i =>
      continuous_iff_continuousAt.2 fun x => (continuousAt_pi.1 (u _ x.2).1 i).comp continuousAt_subtype_val)) _) _⟩, fun _ => rfl⟩
  exact (matrix_linear_le_of_matrix_lem_2 (f := fun e : (fun e : {p : A × Y // p.2 ∈ Z p.1} => e.1.1) ⁻¹' U => e.1.1.2) (r := fun e => r e.1.1.1) (by fun_prop)
    ((u _ e.2).1.comp_of_eq (by fun_prop) rfl) (u _ e.2).2.1 (.of_forall fun e => ⟨_, hx e⟩) (hx e)).mono
      fun e' q => (u _ e'.2).2.1 ((hx e').trans q.symm)
end

theorem prod_eq_lem_2 : IsMatrixLinearNeZeroPred52 := fun e σ I _ _ ⟨i₀⟩ Ω S o c h => by
  classical
  obtain rfl | ⟨w, hw⟩ := Ω.eq_empty_or_nonempty
  · exact ⟨0, fun _ => False.elim, fun _ => False.elim⟩
  have := c.contractibleSpace ⟨w, hw⟩
  have := o.locallyPathConnectedSpace
  have IsNormLePred22 := polynomial_rings_iff_lem_290 (I := I) (Z := fun a : Ω => S a) fun a => by
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := h a a.2
    refine ⟨fun b i => g i b, (continuousAt_subtype_val.eventually ((eventually_all.2 fun i => (g1 i).eventually_analyticAt).and
      ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n : i ≠ j =>
        abelian_heights_eventually_lem_10 (g1 i).continuousAt (g1 j).continuousAt (g2.ne n)).and coreArithmeticDef_2204))).mono fun b k => ⟨continuousAt_pi.2 fun i =>
          (k.1 i).continuousAt.comp continuousAt_subtype_val, fun i j q => by_contra fun n => k.2.1 i j n q, k.2.2⟩⟩
  obtain ⟨g, -, -, coreArithmeticDef_2204⟩ := h w hw
  obtain ⟨F, -, MatrixLinearNs1124⟩ := (IsNormLePred22.existsUnique_continuousMap_lifts (.id Ω) ⟨w, hw⟩ ⟨(⟨w, hw⟩, g i₀ w), coreArithmeticDef_2204.self_of_nhds.ge ⟨i₀, rfl⟩⟩ rfl).exists
  obtain ⟨f, hf⟩ : ∃ f : (Fin e → ℂ) → σ → ℂ, ∀ a : Ω, f a = (F a).1.2 := ⟨fun v => if k : v ∈ Ω then (F ⟨v, k⟩).1.2 else 0, fun a => dif_pos a.2⟩
  have m : ∀ v ∈ Ω, f v ∈ S v := fun v k => (hf ⟨v, k⟩).symm ▸ (congrArg (fun a : Ω => S a) (congrFun MatrixLinearNs1124 ⟨v, k⟩)).le (F ⟨v, k⟩).2
  have cf : ContinuousOn f Ω := continuousOn_iff_continuous_restrict.2 ((show Continuous fun a => (F a).1.2 by fun_prop).congr
    fun a => (hf a).symm)
  refine ⟨f, fun v k => ?_, m⟩
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := h v k
  obtain ⟨i, q⟩ := coreArithmeticDef_2204.self_of_nhds.le (m v k)
  exact (g1 i).congr (matrix_linear_le_of_matrix_lem_2 (r := fun b i => g i b) (cf.continuousAt (o.mem_nhds k)) (continuousAt_pi.2 fun i => (g1 i).continuousAt) g2
    (by filter_upwards [coreArithmeticDef_2204, o.mem_nhds k] with b x y using x.le (m b y)) q)

theorem mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct := fun σ _ R t S E b n l hS hE h a m => by
  classical
  let G (s : ℕ) (c : Fin s → σ → ℂ) : Prop := (∀ i, S (c i)) ∧ ∀ i j, i ≠ j → ¬ E (c i, c j)
  have ex : ∃ s, ∀ c, ¬ G (s + 1) c := ⟨t, fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q⟩
  obtain ⟨s, s1, s2, c, hc⟩ : ∃ s ≤ t, (∀ c, ¬ G (s + 1) c) ∧ ∃ c, G s c := by
    refine ⟨Nat.find ex, Nat.find_min' ex fun c k => let ⟨i, j, p, q⟩ := h c k.1; k.2 i j p q, Nat.find_spec ex, ?_⟩
    cases e : Nat.find ex with
    | zero => exact ⟨0, finZeroElim, finZeroElim⟩
    | succ s => simpa using Nat.find_min ex (e ▸ s.lt_succ_self)
  have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (A 1 R) := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b
  have up : ∀ j, R ≤ A j R := fun j => K.P.matrix_linear_le_lem_576 j R
  have c0 : ∀ r, diff_deriv_eq_lem ℂ Unit ≤ r := fun r => by simp [diff_deriv_eq_lem, MatrixLinearNs44.ι]
  have c1 : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using n
  have c2 : diff_deriv_eq_lem ℂ (Fin s → σ → ℂ) ≤ A 1 R := by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (j := 0) (s1.trans l) n
  have matrix_linear_eq_lem_12938 : diff_deriv_eq_lem ℂ (Unit × (Fin s → σ → ℂ)) ≤ A 1 R := by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using c2
  have combinatoricsGraphDef_634 : diff_deriv_eq_lem ℂ ((σ → ℂ) × (σ → ℂ)) ≤ A 1 R := by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using ArtinGaloisNs2270.ad b (j := 0) n n
  have p : ∀ i, MatrixLinearNs2040 ℂ (A 1 R) fun x : Unit × (Fin s → σ → ℂ) => x.2 i := fun i j =>
    K.P.matrix_linear_eq_lem_5714 (K := ℂ) (α := Unit × (Fin s → σ → ℂ)) (K.P.IsCoreArithmeticEqPred2 mvpoly_poly_eq_lem_1986) (Sum.inr (i, j))
  have d : IsArtinGaloisEqPred1512 (A 2 R) fun x : Unit × (Fin s → σ → ℂ) => G s x.2 := fun _ x _ x' q k =>
    ⟨fun i => (K.CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ _ mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_12938 (c1.trans (up 1))).2.2.2.2.2.2 artinGaloisDef_1422 _ _ (p i) (K.P.matrix_linear_eq_lem_5486 hS (up 1)) _ _ _ _ q (k.1 i),
      fun i j ne r => k.2 i j ne ((K.CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ _ _ _ mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634).2.2.2.2.2.2 artinGaloisDef_1422 (fun x => (x.2 i, x.2 j)) _ (Sum.rec (p i) (p j))
        (K.P.matrix_linear_eq_lem_5486 hE (up 1)) _ _ _ _ (K.P.matrix_linear_le_lem_556 q) r)⟩
  obtain ⟨c', k, r⟩ := (K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (c0 _) (c2.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 one_le_two)) _ d () () c hc).1
  have al : IsArtinGaloisEqPred1018 ℂ (A 5 R) c' := K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ (A 4 R) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (c0 _) (c2.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega))) () c' (fun j => j.elim) r
  by_contra! z
  have z' := fun i => z (c' i) (k.1 i) fun j => (al (i, j)).imp fun _ u => ⟨u.1, u.2.1.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega)),
    fun i => (u.2.2.1 i).trans (Nat.cast_le.2 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega))), u.2.2.2⟩
  exact s2 (Fin.cons a c') ⟨Fin.cases m k.1, Fin.cases (Fin.cases (fun u => (u rfl).elim) fun j _ => (z' j).1)
    fun i => Fin.cases (fun _ => (z' i).2) fun j u => k.2 i j fun v => u (congrArg _ v)⟩

end PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs3976
