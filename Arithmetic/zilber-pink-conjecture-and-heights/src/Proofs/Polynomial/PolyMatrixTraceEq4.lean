import Proofs.Polynomial.PolyMatrixFinrankLe7
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs1657
open Matrix Filter Topology aux_sym_6671.L Polynomial
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : aux_sym_5046 D.n F}
  {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {x : aux_sym_3583 D.n ℚ}

theorem aux_sym_8277 (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem alg_hom_eq_lem_121 (a : aux_sym_5046 D.n ℚ) : (algebraMap F K).mapMatrix (aux_sym_3042 F a) = aux_sym_3042 K a := Matrix.ext fun _ _ => aux_sym_8277 _
theorem aux_sym_4391 (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (aux_sym_3583 D.n ℚ)))) (W : Submodule K (aux_sym_3583 D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [aux_eq_lem_2050]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => aux_sym_8277 _]
    exact hW z hz
theorem aux_lem_12259 (h : aux_sym_10005 D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem aux_eq_lem_12262 (h : aux_sym_10005 D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem aux_mem_lem_1392 {c} (h : c ∈ AuxNs31 D K) (P : ℚ[X]) : aeval c P ∈ AuxNs31 D K :=
  Algebra.adjoin_le (S := (AuxNs31 D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem aux_sym_7224 (h : aux_sym_10005 D α y x) : aux_sym_3042 K α ∈ AuxNs31 D K := by
  obtain ⟨P, rfl⟩ := aux_lem_12259 h
  rw [← aeval_algHom_apply, aux_sym_4224]
  exact aux_mem_lem_1392 (aux_sym_7747 _) P
theorem aux_sym_5331 {p c c' : aux_sym_5046 D.n K} (ψ χ : aux_sym_5046 D.n K →ₗ[K] aux_sym_5046 D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem aux_sym_3907 (el : nhdsNormExpDef) (aux_sym_8942 : auxDef_9921) : algHomDef_153 := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : aux_sym_9224 π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have aux_sym_1123 : aux_sym_9224 p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (aux_sym_3583 D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, aux_sym_10005 D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => aux_sym_4391 (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ h_step_46040 mδ nd hρ tr => ?_⟩
  · have aux_sym_9717 := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => aux_lem_2096 (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, aux_sym_1123.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [aux_sym_1123.aux_sym_1028, aux_sym_10576.aux_sym_1028 az.2, a, b]
    · obtain ⟨P, hP⟩ := aux_eq_lem_12262 e
      have m := aux_sym_7224 (K := K) e
      have := aux_sym_5331 (p := p) (c := aux_sym_3042 K α) (c' := aux_sym_3042 K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', aux_sym_1123.mul m, ← mul_assoc, show z * (p * aux_sym_3042 K α) = p * aux_sym_3042 K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, aux_sym_4224, aux_sym_1123.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact aux_sym_9717.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (aux_sym_5046 D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have aux_sym_4542 : ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → aux_sym_3042 F w.prod ∈ AuxNs31 D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact aux_sym_7224 e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ AuxNs31 D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := aux_lem_12259 e
    exact ⟨_, aux_mem_lem_1392 (aux_sym_7747 x') P, (h P).1 hP⟩
  have aux_sym_7274 : ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ AuxNs31 D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, aux_sym_1123.id, mul_assoc, aux_sym_1123.mul c1, d2, ← aux_sym_1123.mul c1]⟩
  let a := fun w : List (aux_sym_5046 D.n ℚ) => π * aux_sym_3042 F w.prod
  let a' := fun w : List (aux_sym_5046 D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (aux_sym_4542 w m)], by
      obtain ⟨c, c1, c2⟩ := aux_sym_7274 w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← aux_sym_1123.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ AuxNs31 D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ AuxNs31 D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.aux_sym_294 ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, aux_sym_8753⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← aux_sym_8753, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ AuxNs31 D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := red (Algebra.adjoin F (aux_sym_3042 F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact aux_sym_7224 e)) (aux_sym_4391 (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (aux_sym_3042 F '' 𝒜))).comap (aux_sym_5248 D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (aux_sym_3042 F '' 𝒜)
          rw [aux_eq_lem_5927]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (aux_sym_3042 F '' 𝒜)
          rw [← aux_sym_4224]
          exact mem_of_subalgebra_lem_32 _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← aux_sym_6691]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (aux_sym_10541 _ _ aux_sym_8407)
    rintro _ ⟨w, aux_sym_3055, aux_sym_2416, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at aux_sym_2416
    exact Submodule.subset_span ⟨⟨w, aux_sym_3055, aux_sym_2416⟩, congrArg (π * ·) (map_list_prod (aux_sym_3042 F) w)⟩
  have aux_sym_9486 : aux_sym_3042 F δ ∈ AuxNs31 D F := mem_of_subalgebra_lem_32 _ (by rintro _ ⟨x, -, rfl⟩; rw [aux_sym_4224]; exact aux_sym_7747 _) mδ
  obtain ⟨⟨η, h_step_17050⟩, h_step_25330⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, aux_sym_9486⟩ : AuxNs31 D F))).1
    (fun u v e => Subtype.ext ((h_step_46040.map (aux_sym_3042 F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace h_step_25330 : aux_sym_3042 F δ * η = 1 := congrArg Subtype.val h_step_25330
  have aux_sym_8415 : B ≤ AuxNs31 D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact aux_sym_7747 _)
  let aux_sym_10372 := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have aux_sym_5336 : ∀ c ∈ AuxNs31 D F, (algebraMap F K).mapMatrix (π * c) ∈ aux_sym_10372 := fun c m =>
    Submodule.span_le (p := (aux_sym_10372.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have aux_sym_5555 : aux_sym_10372 * aux_sym_10372 ≤ aux_sym_10372 := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := aux_sym_5336 _ (mul_mem (aux_sym_4542 w.1 w.2.1) (aux_sym_4542 v.1 v.2.1))
    rwa [cF.mul (aux_sym_4542 w.1 w.2.1), map_mul] at this
  have aux_sym_3657 : ∀ c ∈ AuxNs31 D K, p * c ∈ aux_sym_10372 := fun c m => aux_sym_1123.aux_sym_294 aux_sym_10372 (by simpa using aux_sym_5336 1 (one_mem _))
    (top (aux_sym_10372.comap (LinearMap.mulLeft K p ∘ₗ aux_sym_5248 D.L K)) (algebraMap F K) fun x => by
      have := aux_sym_5336 _ (aux_sym_7747 x)
      rwa [map_mul, aux_eq_lem_10227] at this) (fun _ _ _ _ u v => aux_sym_5555 (Submodule.mul_mem_mul u v)) m
  have aux_sym_1141 : ∀ ε ∈ ℰ, ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * aux_sym_3042 F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = aux_sym_3042 F δ * aux_sym_3042 F w.prod from map_mul (aux_sym_3042 F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.aux_sym_1126 aux_sym_9486, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, aux_sym_11010, aux_sym_7854⟩ := aux_sym_8942 F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * aux_sym_3042 F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (aux_sym_4542 w.1 w.2.1)]; exact sp _ (mul_mem (aux_sym_4542 w.1 w.2.1) (aux_sym_4542 v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, aux_sym_8407, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B aux_sym_8415 (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (aux_sym_4542 w.1 w.2.1)) hb
      refine nd b aux_sym_8407 fun ε m b' m' => ?_
      have : (ε * aux_sym_3042 F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * aux_sym_3042 F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem h_step_17050 (aux_sym_8415 m')))
      rwa [mul_assoc, ← cF.mul (mul_mem h_step_17050 (aux_sym_8415 m')), ← mul_assoc, mul_assoc ε, ← cF.aux_sym_1126 aux_sym_9486, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, h_step_25330, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := aux_sym_7274 w.1 w.2.1; exact (congrArg (· ∈ aux_sym_10372) c2).mpr (aux_sym_3657 c c1)) fun ⟨ε, u⟩ w v => by
      have aux_sym_8753 := u.2.2
      have aux_sym_2416 := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨aux_sym_1141 _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), aux_sym_1141 _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using aux_sym_11010 ⟨[], by simp, Nat.zero_le _⟩
  have aux_sym_1323 : ∀ α ∈ 𝒜, ψ (p * aux_sym_3042 K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * aux_sym_3042 F [α].prod)) = p * ([α].map ρ).prod :=
      aux_sym_11010 ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, alg_hom_eq_lem_121, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, aux_sym_1123.id, ← c2] at this
  have aux_sym_1492 : ∀ c ∈ AuxNs31 D K, ∀ d ∈ AuxNs31 D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => aux_sym_7854 _ (aux_sym_3657 c u) _ (aux_sym_3657 d v)
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_decl_416 aux_sym_1123 ψ q0 aux_sym_1492 fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (aux_sym_5248 D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ aux_sym_5248 D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [aux_sym_1123.aux_sym_1028, aux_sym_1123.aux_sym_1028, aux_eq_lem_5927, aux_eq_lem_5927, u, v, map_sub, ← aux_sym_1123.l, ← aux_sym_1123.l, aux_sym_1492 _ (aux_sym_7747 x) _ (aux_sym_7747 y), aux_sym_1492 _ (aux_sym_7747 y) _ (aux_sym_7747 x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := aux_eq_lem_12262 e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := aux_sym_5331 (p := p) (c := aux_sym_3042 K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, aux_sym_1123.mul (pow_mem (aux_sym_7224 e) k), aux_sym_1492 _ (pow_mem (aux_sym_7224 e) k) _ (aux_sym_7224 e), ih, aux_sym_1323 α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, aux_sym_4224, ← (h P).2 hP, aux_sym_1123.l, aux_sym_1123.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, aux_sym_1123.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, aux_sym_8753, aux_sym_10939, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← aux_sym_1323 α m, u4 _ (aux_sym_7224 e), ← mul_assoc]; rfl

end aux_sym_6671.aux_sym_2962.AuxNs1657
