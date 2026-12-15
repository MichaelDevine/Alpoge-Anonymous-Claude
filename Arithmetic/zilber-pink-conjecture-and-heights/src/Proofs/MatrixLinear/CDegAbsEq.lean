import Proofs.MatrixLinear.CMvpolyPoly182

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)

section
variable {κ : Type} {n N : ℕ} {α : Fin n → κ →₀ ℕ}
theorem deg_abs_eq_lem_4 (x : κ → ℂ) (a : Fin n →₀ ℕ) : mvpolyPolyDef_182 (prod_eq_lem_2 α x) a = mvpolyPolyDef_182 x (linearCombination ℕ α a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_2014, h, h']
  | single i e => rw [Finsupp.linearCombination_single, matrix_linear_eq_lem_8246, matrix_linear_eq_lem_1586]; rfl
theorem deg_abs_sum_exists_lem (h : ∀ i, degree (α i) = N) (a : Fin n →₀ ℕ) : degree (linearCombination ℕ α a) = degree a * N := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, map_add, map_add, h, h', add_mul]
  | single i e => rw [Finsupp.linearCombination_single, map_nsmul, h, Finsupp.degree_single, smul_eq_mul]
theorem rep (a : Fin n →₀ ℕ) : ∀ e, degree a = e → ∃ j : Fin e → Fin n, linearCombination ℕ α a = ∑ i, α (j i) := by
  induction a using Finsupp.induction_linear with
  | zero => rintro _ rfl; exact ⟨Fin.elim0, by simp⟩
  | add a b h h' =>
    rintro _ rfl
    obtain ⟨j, hj⟩ := h _ rfl
    obtain ⟨j', hj'⟩ := h' _ rfl
    rw [map_add, map_add]
    exact ⟨Fin.append j j', by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hj, hj']⟩
  | single i e =>
    rintro _ rfl
    exact ⟨fun _ => i, by simp⟩
end

theorem tensorLiouvilleDef_6 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {s : complexAnalyticDef_96 r → ℂ} (s0 : ∀ o, s o ≠ 0) :
    ∃ T' ∈ absDef_574 g r, ∃ t : ℂ, (fun k => s k.1 * co M T k) = t • co M T' := by
  choose w hw using fun o => (⟨_, polynomial_rings_exists_lem_828 (s0 o)⟩ : ∃ w, ex w = s o)
  obtain ⟨S, IsMatrixSumEqPred2, e⟩ := matrix_linear_eq_lem_5976 w
  refine ⟨_, (matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h IsMatrixSumEqPred2).1, ex (w none), funext fun k => ?_⟩
  rw [Pi.smul_apply, (matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 h IsMatrixSumEqPred2).2, ← hw, e, artin_galois_eq_lem_10166, smul_eq_mul, mul_assoc]

theorem matrix_linear_eq_lem_13210 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (cl : CoreArithmeticNs2082) : IsTensorLiouvilleMemPred10 := by
  refine fun g => ConvexMeasureNs412.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 IsMatrixSumEqPred2 => ?_
  classical
  have b := coreArithmeticDef_2492 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (complexAnalyticDef_96 r → ℤ) →ₗ[ℤ] (SchemesCurvesNs400 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ SchemesCurvesNs400 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (tensorLiouvilleDef_74 g r M →₀ ℕ) := {β | ∀ v ∈ SchemesCurvesNs400 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (complexAnalyticDef_96 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [core_arithmetic_prop_lem_2660, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have MatrixLinearNs996 : 0 < Fintype.card (complexAnalyticDef_96 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (complexAnalyticDef_96 r) * (K + 1) = N at dA MatrixLinearNs996
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, primeDef_258⟩ : ∃ α : Fin n → tensorLiouvilleDef_74 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', IsDegMemPred 𝔲 (α i) (α i') := fun i i' => matrix_linear_iff_lem_942.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : complexAnalyticDef_96 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => primeDef_258 (matrix_det_eq_lem c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_1496, prod_eq_lem_68]
  choose ι hι using fun c (k : tensorLiouvilleDef_74 g r M) => primeDef_258 (matrix_det_eq_lem c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_1496, map_add, prod_eq_lem_68, combinatorics_graph_prop_lem_1212, up]
  choose tensorLiouvilleDef_126 hp using fun c i => primeDef_258 (matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_1496, prod_eq_lem_68, sum_eq_lem_1496]
  have log_norm_eventually_lem_2 : ∀ c β, β + degree β • α (i₀ c) = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, combinatorics_graph_prop_lem_1212, matrix_linear_eq_lem_12092]
      conv_lhs => rw [← up k.1]
      simp only [map_add, matrix_linear_eq_lem_12092, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (complexAnalyticDef_96 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : complexAnalyticDef_96 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ matrix_det_eq_lem c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := primeDef_258 (matrix_det_eq_lem c fun o => (K + 1 + a o).toNat) fun v core_arithmetic_eq_lem_15176 => by
        rw [sum_eq_lem_1496, prod_eq_lem_68, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v core_arithmetic_eq_lem_15176, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_eq_hyp_8490, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_eq_hyp_8490]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have inj_ne_zero_lem_14 : ∀ {x : tensorLiouvilleDef_74 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, mvpolyPolyDef_182 x (matrix_det_eq_lem c d) ≠ 0 := fun h d => by
    rw [prod_eq_lem_58]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ absDef_574 g r, ∀ s : Finset (tensorLiouvilleDef_74 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsDegMemPred 𝔲 β β') →
      ∃ (γ : tensorLiouvilleDef_74 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : complexAnalyticDef_96 r → ℕ), ∀ o, IsMvpolyPolyCardExistsPred10 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (IsMvpolyPolyCardExistsPred10 β₀), fun o => _ - IsMvpolyPolyCardExistsPred10 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (matrix_det_eq_lem c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (IsMvpolyPolyCardExistsPred10 β o : ℤ) - IsMvpolyPolyCardExistsPred10 β₀ o) ((hφ _).2 fun v core_arithmetic_eq_lem_15176 => by
        have := matrix_linear_iff_lem_942.1 (hs β hβ β₀ hβ₀) v core_arithmetic_eq_lem_15176
        rw [sum_eq_lem_1496, sum_eq_lem_1496, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) = matrix_det_eq_lem c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = matrix_det_eq_lem c (IsMvpolyPolyCardExistsPred10 β) + matrix_det_eq_lem c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [log_norm_eventually_lem_2]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨matrix_det_eq_lem c d₀ + m • α (i₀ c), degree z₀, supp_deg_iff_lem.1 (by
      rw [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_8246, h₀]; exact mul_ne_zero (inj_ne_zero_lem_14 hc _) (pow_ne_zero _ (inj_ne_zero_lem_14 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 ?_)
    rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M, ∀ i, (∀ x : tensorLiouvilleDef_74 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → mvpolyPolyDef_182 x (α i) ≠ 0) → i ∈ V, IsMatrixSumEqPred2,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, polynomial_rings_mem_lem_236⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, IsCoreArithmeticExistsPred468, hρ⟩ => ?_, ?_⟩,
    fun π i => primeDef_258 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact inj_ne_zero_lem_14 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => mvpolyPolyDef_182 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 polynomial_rings_mem_lem_236 i (hc i h)
    have TensorLiouvilleStruct38 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → mvpolyPolyDef_182 y z = mvpolyPolyDef_182 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right MatrixLinearNs996 (by rw [← deg_abs_sum_exists_lem dg, ← deg_abs_sum_exists_lem dg, e])))) fun T _ => by
          rw [map_sub, supp_iff_lem_56, supp_iff_lem_56, deg_abs_eq_lem_4, deg_abs_eq_lem_4, e, sub_self]
      rwa [map_sub, supp_iff_lem_56, supp_iff_lem_56, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (Set.range fun o i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) (fun i => y (tensorLiouvilleDef_126 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ inj_ne_zero_lem_14 h _) fun p q h => by
        have := TensorLiouvilleStruct38 (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (p i)) (∑ i, Finsupp.single (tensorLiouvilleDef_126 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (matrix_det_eq_lem c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (IsMvpolyPolyCardExistsPred10 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [abs_sum_prod_mem_lem_2, matrix_linear_eq_lem_1586] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have sumDef_200 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ inj_ne_zero_lem_14 h _
    have core_arithmetic_le_lem_1694 : ∀ k, (∀ x : tensorLiouvilleDef_74 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (hc _ fun x a a' => by
      rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one]; exact mul_ne_zero (inj_ne_zero_lem_14 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      core_arithmetic_le_lem_1694 _ fun x a _ => a u h⟩, fun o => ⟨c o, core_arithmetic_le_lem_1694 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, matrix_linear_eq_lem_13820]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change mvpolyPolyDef_182 _ _ = 0
              rw [h₀, prod_eq_lem_58]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := tensorLiouvilleDef_6 (M := M) l mvpoly_poly_eq_lem_1986 hT fun o => mul_ne_zero (torus_fourier_ne_zero_lem_4 (τ o))
              (inj_ne_zero_lem_14 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change mvpolyPolyDef_182 _ _ = _; rw [hι, matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one])
        rw [map_mul, eval_X, matrix_linear_eq_lem_13820] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left sumDef_200
    refine ⟨T, hT, matrix_linear_eq_lem_12252 (matrix_linear_prop_of_deg_lem dg par) (matrix_linear_eq_lem_3008 ⟨y (i₀ c) ^ N, pow_ne_zero _ sumDef_200, funext fun i => ?_⟩)⟩
    have := TensorLiouvilleStruct38 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (tensorLiouvilleDef_126 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← log_norm_eventually_lem_2, dg])
    simp only [matrix_linear_eq_lem_2014, matrix_linear_eq_lem_1586, pow_one, matrix_linear_eq_lem_2352] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, primeSpectrumIdealPrimeSpectrumDef_10]
    refine (deg_eq_lem_64 _ _ _).trans ?_
    rw [abs_eq_lem_658, sum_eq_lem_1496]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', IsDegMemPred 𝔲 β β' → mvpolyPolyDef_182 (co M T') β * mvpolyPolyDef_182 (co M T) β' = mvpolyPolyDef_182 (co M T') β' * mvpolyPolyDef_182 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := IsAbsExistsPred358 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, prod_eq_lem_2 α (co M T') (j i) = ρ ^ e * ∏ i, prod_eq_lem_2 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (mvpolyPolyDef_182 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (matrix_linear_eq_lem_11870 (by simp))
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := submodule_exists_of_sum_prod_lem (SchemesCurvesNs400 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_lem_58]
        rw [div_eq_div_iff (inj_ne_zero_lem_14 hc _) (inj_ne_zero_lem_14 hc _)]
        exact cr _ _ (matrix_linear_iff_lem_942.2 fun v core_arithmetic_eq_lem_15176 => by rw [sum_eq_lem_1496, sum_eq_lem_1496, prod_eq_lem_68, prod_eq_lem_68, h v core_arithmetic_eq_lem_15176])
    obtain ⟨a, S, m, e2⟩ := matrix_linear_exists_of_submodule_lem_2 hw
    obtain ⟨m', matrix_linear_eq_lem_9940⟩ := matrix_linear_mem_lem_2646 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, torus_fourier_ne_zero_lem_4 a, funext fun k => by
      rw [e1, Pi.smul_apply, matrix_linear_eq_lem_9940, primeSpectrumIdealPrimeSpectrumDef_10, e2, artin_galois_eq_lem_10166, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine matrix_linear_eq_lem_12252 ?_ (matrix_linear_prop_of_deg_lem dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (abs_exists_lem_138 l IsMatrixSumEqPred2 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, torus_fourier_ne_zero_lem_4 (core_arithmetic_le_lem_114 (α (i₀ c)) S), funext fun i =>
      (matrix_linear_eq_lem_7250 l mvpoly_poly_eq_lem_1986 hT (submodule_abs_eq_lem_4 IsMatrixSumEqPred2 m) (α i)).trans (by rw [submodule_exists_lem_32 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end OptimalSubvarieties.C
