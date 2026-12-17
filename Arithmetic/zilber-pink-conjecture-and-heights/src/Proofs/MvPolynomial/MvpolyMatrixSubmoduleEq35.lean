import Proofs.MvPolynomial.MvpolyMatrixSubmodule59

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)

section
variable {κ : Type} {n N : ℕ} {α : Fin n → κ →₀ ℕ}
theorem eq_of_complex_lem_435 (x : κ → ℂ) (a : Fin n →₀ ℕ) : aux_sym_1403 (aux_sym_176 α x) a = aux_sym_1403 x (linearCombination ℕ α a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [map_add, aux_eq_lem_2507, aux_eq_lem_2507, h, h']
  | single i e => rw [Finsupp.linearCombination_single, aux_eq_lem_9712, finsupp_eq_lem_18]; rfl
theorem aux_eq_lem_11961 (h : ∀ i, degree (α i) = N) (a : Fin n →₀ ℕ) : degree (linearCombination ℕ α a) = degree a * N := by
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

theorem aux_sym_226 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {s : aux_sym_6554 r → ℂ} (s0 : ∀ o, s o ≠ 0) :
    ∃ T' ∈ aux_sym_10858 g r, ∃ t : ℂ, (fun k => s k.1 * co M T k) = t • co M T' := by
  choose w hw using fun o => (⟨_, log_eq_of_complex_lem_4 (s0 o)⟩ : ∃ w, ex w = s o)
  obtain ⟨S, aux_sym_4960, e⟩ := eq_of_complex_lem_454 w
  refine ⟨_, (aux_eq_lem_15581 l aux_sym_8407 h aux_sym_4960).1, ex (w none), funext fun k => ?_⟩
  rw [Pi.smul_apply, (aux_eq_lem_15581 l aux_sym_8407 h aux_sym_4960).2, ← hw, e, aux_lem_32162, smul_eq_mul, mul_assoc]

theorem aux_lem_31368 (G : AuxStruct184) (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (cl : aux_sym_5538) : auxDef_8166 := by
  refine fun g => AuxNs1460.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 aux_sym_4960 => ?_
  classical
  have b := aux_sym_9404 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (aux_sym_6554 r → ℤ) →ₗ[ℤ] (aux_sym_4202 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ aux_sym_4202 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (aux_sym_3063 g r M →₀ ℕ) := {β | ∀ v ∈ aux_sym_4202 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (aux_sym_6554 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [aux_sym_7558, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have aux_sym_3759 : 0 < Fintype.card (aux_sym_6554 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (aux_sym_6554 r) * (K + 1) = N at dA aux_sym_3759
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, aux_sym_9982⟩ : ∃ α : Fin n → aux_sym_3063 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', sumDef_207 𝔲 (α i) (α i') := fun i i' => aux_sym_7912.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : aux_sym_6554 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => aux_sym_9982 (aux_decl_220 c fun _ => K + 1) fun v _ => by rw [sum_eq_lem_514, aux_eq_lem_2537]
  choose ι hι using fun c (k : aux_sym_3063 g r M) => aux_sym_9982 (aux_decl_220 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [sum_eq_lem_514, map_add, aux_eq_lem_2537, aux_lem_25366, up]
  choose aux_sym_6129 hp using fun c i => aux_sym_9982 (aux_decl_220 c (aux_sym_2926 (α i))) fun v h => by rw [← hα i v h, sum_eq_lem_514, aux_eq_lem_2537, sum_eq_lem_514]
  have aux_sym_5416 : ∀ c β, β + degree β • α (i₀ c) = aux_decl_220 c (aux_sym_2926 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, aux_lem_25366, finsupp_eq_lem_155]
      conv_lhs => rw [← up k.1]
      simp only [map_add, finsupp_eq_lem_155, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (aux_sym_6554 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : aux_sym_6554 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ aux_decl_220 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := aux_sym_9982 (aux_decl_220 c fun o => (K + 1 + a o).toNat) fun v aux_sym_6589 => by
        rw [sum_eq_lem_514, aux_eq_lem_2537, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v aux_sym_6589, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', h_step_48525, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, h_step_48525]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have aux_sym_5479 : ∀ {x : aux_sym_3063 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, aux_sym_1403 x (aux_decl_220 c d) ≠ 0 := fun h d => by
    rw [prod_eq_of_complex_lem_3]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ aux_sym_10858 g r, ∀ s : Finset (aux_sym_3063 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, sumDef_207 𝔲 β β') →
      ∃ (γ : aux_sym_3063 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : aux_sym_6554 r → ℕ), ∀ o, aux_sym_2926 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (aux_sym_2926 β₀), fun o => _ - aux_sym_2926 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (aux_decl_220 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (aux_sym_2926 β o : ℤ) - aux_sym_2926 β₀ o) ((hφ _).2 fun v aux_sym_6589 => by
        have := aux_sym_7912.1 (hs β hβ β₀ hβ₀) v aux_sym_6589
        rw [sum_eq_lem_514, sum_eq_lem_514, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) = aux_decl_220 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + aux_decl_220 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = aux_decl_220 c (aux_sym_2926 β) + aux_decl_220 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [aux_sym_5416]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨aux_decl_220 c d₀ + m • α (i₀ c), degree z₀, aux_iff_lem_1413.1 (by
      rw [aux_eq_lem_2507, aux_eq_lem_9712, h₀]; exact mul_ne_zero (aux_sym_5479 hc _) (pow_ne_zero _ (aux_sym_5479 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right aux_sym_3759 ?_)
    rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : aux_sym_6554 r → aux_sym_6119 g M, ∀ i, (∀ x : aux_sym_3063 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → aux_sym_1403 x (α i) ≠ 0) → i ∈ V, aux_sym_4960,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, aux_sym_3895⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, aux_sym_9724, hρ⟩ => ?_, ?_⟩,
    fun π i => aux_sym_9982 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact aux_sym_5479 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => aux_sym_1403 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 aux_sym_3895 i (hc i h)
    have aux_sym_8121 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → aux_sym_1403 y z = aux_sym_1403 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right aux_sym_3759 (by rw [← aux_eq_lem_11961 dg, ← aux_eq_lem_11961 dg, e])))) fun T _ => by
          rw [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, eq_of_complex_lem_435, eq_of_complex_lem_435, e, sub_self]
      rwa [map_sub, eval_eq_of_complex_lem_14, eval_eq_of_complex_lem_14, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (Set.range fun o i => (aux_sym_2926 (α i) o : ℚ)) (fun i => y (aux_sym_6129 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ aux_sym_5479 h _) fun p q h => by
        have := aux_sym_8121 (∑ i, Finsupp.single (aux_sym_6129 c i) (p i)) (∑ i, Finsupp.single (aux_sym_6129 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (aux_decl_220 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (aux_sym_2926 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [sum_prod_eq_of_finset_lem_2, finsupp_eq_lem_18] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have aux_sym_3129 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ aux_sym_5479 h _
    have aux_sym_2778 : ∀ k, (∀ x : aux_sym_3063 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (aux_ne_zero_lem_866 _) (hc _ fun x a a' => by
      rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one]; exact mul_ne_zero (aux_sym_5479 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      aux_sym_2778 _ fun x a _ => a u h⟩, fun o => ⟨c o, aux_sym_2778 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_eq_lem_132]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change aux_sym_1403 _ _ = 0
              rw [h₀, prod_eq_of_complex_lem_3]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := aux_sym_226 (M := M) l aux_sym_8407 hT fun o => mul_ne_zero (aux_ne_zero_lem_866 (τ o))
              (aux_sym_5479 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← aux_lem_5346 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change aux_sym_1403 _ _ = _; rw [hι, aux_eq_lem_2507, finsupp_eq_lem_18, pow_one])
        rw [map_mul, eval_X, eval_eq_lem_132] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left aux_sym_3129
    refine ⟨T, hT, aux_lem_29024 (aux_lem_7989 dg par) (aux_lem_7253 ⟨y (i₀ c) ^ N, pow_ne_zero _ aux_sym_3129, funext fun i => ?_⟩)⟩
    have := aux_sym_8121 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (aux_sym_6129 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← aux_sym_5416, dg])
    simp only [aux_eq_lem_2507, finsupp_eq_lem_18, pow_one, aux_eq_lem_2940] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, aux_sym_8790]
    refine (eq_of_complex_lem_632 _ _ _).trans ?_
    rw [eq_of_complex_lem_447, sum_eq_lem_514]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', sumDef_207 𝔲 β β' → aux_sym_1403 (co M T') β * aux_sym_1403 (co M T) β' = aux_sym_1403 (co M T') β' * aux_sym_1403 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := aux_sym_10162 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, aux_sym_176 α (co M T') (j i) = ρ ^ e * ∏ i, aux_sym_176 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (aux_sym_1403 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (aux_lem_28150 (by simp))
    obtain ⟨w, hw, aux_sym_8790⟩ := aux_sym_1516 (aux_sym_4202 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← prod_eq_of_complex_lem_3]
        rw [div_eq_div_iff (aux_sym_5479 hc _) (aux_sym_5479 hc _)]
        exact cr _ _ (aux_sym_7912.2 fun v aux_sym_6589 => by rw [sum_eq_lem_514, sum_eq_lem_514, aux_eq_lem_2537, aux_eq_lem_2537, h v aux_sym_6589])
    obtain ⟨a, S, m, e2⟩ := complex_eq_of_submodule_lem hw
    obtain ⟨m', aux_sym_7858⟩ := aux_eq_lem_15581 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, aux_ne_zero_lem_866 a, funext fun k => by
      rw [e1, Pi.smul_apply, aux_sym_7858, aux_sym_8790, e2, aux_lem_32162, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (aux_lem_8873 l aux_sym_4960 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine aux_lem_29024 ?_ (aux_lem_7989 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (aux_lem_8873 l aux_sym_4960 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, aux_ne_zero_lem_866 (aux_decl_439 (α (i₀ c)) S), funext fun i =>
      (aux_eq_lem_8435 l aux_sym_8407 hT (aux_lem_6210 aux_sym_4960 m) (α i)).trans (by rw [eq_of_complex_lem_344 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end aux_sym_2832.C
