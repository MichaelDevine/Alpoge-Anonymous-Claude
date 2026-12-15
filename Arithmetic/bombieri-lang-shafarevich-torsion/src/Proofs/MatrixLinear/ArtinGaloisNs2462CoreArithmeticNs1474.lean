import Proofs.ArtinGalois.ArtinGaloisNs2462PolynomialRingsNs1928
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2462
open MvPolynomial IntermediateField ArtinGaloisNs3042 ArtinGaloisNs3042.ArtinGaloisNs1668
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

structure CoreArithmeticNs1474 (T : Set (k →+* k)) {M : ℕ} (δ n : ℕ) (F : Fin (M + 1) → ArtinGaloisNs1316 M k) (Y : Set (Fin (M + 1) → k)) where
  (N r : ℕ)
  I : Ideal (ArtinGaloisNs1316 N k)
  G : Fin (N + 1) → ArtinGaloisNs1316 N k
  Γ : Ideal (MvPolynomial (Fin (M + 1) ⊕ Fin (N + 1)) k)
  prime : I.IsPrime
  hom : Hom I
  prop_fld_2126 : ∀ j, (G j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ G P ∈ I
  nd : ∀ z : Fin (N + 1) → k, I ≤ polyIdealPrimeDef k z → matrix_linear_exists_lem_20 G z = 0 → z = 0
  dim : Algebra.trdeg k (ArtinGaloisNs1316 N k ⧸ I) = n
  lin : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0
  tendsto_eq_lem_400 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (N + 1) → L), polyIdealPrimeDef k x = I → ∀ a ∈ adjoin k (Set.range x),
    (∀ O : ValuationSubring L, Over k O → O.valuation a ≤ valDef_34 O x) → a ∈ Submodule.span k (Set.range x)
  step : ∀ (v : Fin (M + 1) → k) z, Γ ≤ polyIdealPrimeDef k (Sum.elim v z) → Γ ≤ polyIdealPrimeDef k (Sum.elim (matrix_linear_exists_lem_20 F v) (matrix_linear_exists_lem_20 G z))
  scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → Γ ≤ polyIdealPrimeDef k (Sum.elim v z) → Γ ≤ polyIdealPrimeDef k (Sum.elim (c • v) (c ^ r • z))
  fin : ∀ v : Fin (M + 1) → k, {z | Γ ≤ polyIdealPrimeDef k (Sum.elim v z)}.Finite
  dense : ∀ P ∉ I, ∃ p ∈ Y, ∃ z, Γ ≤ polyIdealPrimeDef k (Sum.elim p z) ∧ I ≤ polyIdealPrimeDef k z ∧ (∀ τ ∈ T, ∀ j, τ (z j) = z j) ∧ aeval z P ≠ 0
  twist : ∀ τ ∈ T, ∀ j l, MvPolynomial.map τ (G j) * G l - MvPolynomial.map τ (G l) * G j ∈ I

theorem polynomial_rings_iff_lem_290 [IsAlgClosed k] [CharZero k] (T : Set (k →+* k)) {M δ n : ℕ} {F : Fin (M + 1) → ArtinGaloisNs1316 M k} {Y : Set (Fin (M + 1) → k)}
    {x : Fin (M + 1) → L} (hδ : δ ≠ 0) (h : Top k x) (hh : Hom (polyIdealPrimeDef k x)) {l : Fin (M + 1)} (hl : x l ≠ 0)
    (hF : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ polyIdealPrimeDef k x, bind₁ F P ∈ polyIdealPrimeDef k x)
    (nd : ∀ v : Fin (M + 1) → k, polyIdealPrimeDef k x ≤ polyIdealPrimeDef k v → matrix_linear_exists_lem_20 F v = 0 → v = 0) (dim : Algebra.trdeg k (ArtinGaloisNs1316 M k ⧸ polyIdealPrimeDef k x) = n)
    (hY : ∀ p ∈ Y, polyIdealPrimeDef k x ≤ polyIdealPrimeDef k p) (hd : ∀ G ∉ polyIdealPrimeDef k x, ∃ p ∈ Y, aeval p G ≠ 0)
    (hT : ∀ p ∈ Y, ∀ τ ∈ T, (∀ i, τ (p i) = p i) ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, τ (c * matrix_linear_exists_lem_20 F p i) = c * matrix_linear_exists_lem_20 F p i) :
    Nonempty (CoreArithmeticNs1474 T δ n F Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hδ
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  obtain ⟨φ, hφ⟩ := h.artin_galois_eq_lem_8908 (y := matrix_linear_exists_lem_20 F x) (artin_galois_eq_of_mvpoly_poly_lem_322 (fun i => IsIntegral.of_pow m.succ_pos (val_iff_lem_304 (artin_galois_exists_lem_16 hh hx hF nd i)))
    (fun P hP => (aeval_bind₁ x F P).symm.trans (maps P hP)) dim)
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite k (B k x (r + 1)) := Module.Finite.iff_fg.2 (hr _).1
  obtain ⟨N, β, q, hq⟩ := h.matrixDef_10 hY hd (B k x (r + 1))
  haveI : Nontrivial (B k x (r + 1)) := ⟨⟨⟨_, artin_galois_ne_zero_lem_650 l _⟩, 0, fun e => pow_ne_zero _ hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hw : ∀ j, w j ∈ B k x (r + 1) := fun j => primeSpectrumIdealPrimeSpectrumDef_10 ▸ (β j).2
  have sp : B k x (r + 1) ≤ Submodule.span k (Set.range w) := by
    rw [primeSpectrumIdealPrimeSpectrumDef_10, show (Set.range fun j => (β j : L)) = (B k x (r + 1)).subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent k w := primeSpectrumIdealPrimeSpectrumDef_10 ▸ β.linearIndependent.map' (B k x (r + 1)).subtype (Submodule.ker_subtype _)
  choose G hG h_le_hyp_10430 using fun j => forms (fun j hj => (hr j).2 (Nat.le_of_succ_le hj)) sp m (mul_comm (m + 1) (r + 1) ▸
    artin_galois_le_lem_1912 (w := fun i => φ.toRingHom (x i)) (fun i O hO => by
      rw [show φ.toRingHom (x i) = _ from hφ i]; exact val_le_of_mvpoly_poly_lem_4 O hO x (hF i))
      (artin_galois_mem_lem_608 φ.toRingHom (fun c => ⟨c, φ.commutes c⟩) hx (hw j)))
  replace h_le_hyp_10430 : ∀ j, φ (w j) = matrix_linear_exists_lem_20 G w j := fun j => (h_le_hyp_10430 j).symm
  have hs : ∀ c : k, c ≠ 0 → ∃ s : L →ₐ[k] L, (∀ i, s (x i) = algebraMap k L c * x i) ∧
      ∀ j, s (w j) = algebraMap k L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := h.tensorLiouvilleDef_6 hh hc
    exact ⟨s, hs, fun j => by rw [map_pow]; exact h.artin_galois_eq_lem_2394 hh hl s ((map_ne_zero _).2 hc) hs (hw j)⟩
  have core_arithmetic_le_lem_4728 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i) := fun i =>
    IsIntegral.of_pow r.succ_pos (artin_galois_eq_lem_2652 (Algebra.span_le_adjoin k _ (sp (artin_galois_ne_zero_lem_650 i _))))
  have step : ∀ (v : Fin (M + 1) → k) z, polyIdealPrimeDef k (Sum.elim x w) ≤ polyIdealPrimeDef k (Sum.elim v z) →
      polyIdealPrimeDef k (Sum.elim x w) ≤ polyIdealPrimeDef k (Sum.elim (matrix_linear_exists_lem_20 F v) (matrix_linear_exists_lem_20 G z)) := fun v z core_arithmetic_eq_lem_15176 => by
    convert artin_galois_le_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_15176 φ (Sum.elim (fun i => rename Sum.inl (F i)) fun j => rename Sum.inr (G j)) (by
      rintro (i | j) <;> simp [aeval_rename, matrix_linear_exists_lem_20, hφ, h_le_hyp_10430]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, matrix_linear_exists_lem_20, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → polyIdealPrimeDef k (Sum.elim x w) ≤ polyIdealPrimeDef k (Sum.elim v z) →
      polyIdealPrimeDef k (Sum.elim x w) ≤ polyIdealPrimeDef k (Sum.elim (c • v) (c ^ (r + 1) • z)) := fun v z c hc core_arithmetic_eq_lem_15176 => by
    obtain ⟨s, s1, s2⟩ := hs c hc
    convert artin_galois_le_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_15176 s (Sum.elim (fun i => C c * X (.inl i)) fun j => C (c ^ (r + 1)) * X (.inr j)) (by
      rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := abs_le_lem_6 fun j => val_iff_lem_304 (hw j)
  have hψ : ∀ τ ∈ T, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) ∧ ∀ j, ψ (w j) = w j := fun τ hτ => by
    have e : ∀ p ∈ Y, ∀ P, aeval p (MvPolynomial.map τ P) = 0 ↔ aeval p P = 0 := fun p hp P => by
      rw [← mvpoly_poly_eq_lem_416 τ τ (fun _ => rfl) (hT p hp τ hτ).1, map_eq_zero]
    obtain ⟨ψ, hψ⟩ := h.lift ((aeval x : ArtinGaloisNs1316 M k →ₐ[k] L).toRingHom.comp (MvPolynomial.map τ)) fun P =>
      ⟨fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd P b; exact c ((e p hp P).1 (hY p hp a)),
        fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd _ b; exact c ((e p hp P).2 (hY p hp a))⟩
    refine ⟨ψ, hψ, fun j => ?_⟩
    have a1 : (fun i => ψ (x i)) = x := funext fun i => by simpa using hψ (X i)
    have a2 : ψ (w j) ∈ B k x (r + 1) := by
      have := artin_galois_mem_lem_608 ψ (fun c => ⟨τ c, by simpa using hψ (C c)⟩) hx (hw j)
      rwa [a1] at this
    subst primeSpectrumIdealPrimeSpectrumDef_10
    refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2⟩) (y := β j) fun i => ?_)
    refine (artin_galois_eq_lem_7754 (hY _ (hq i).1) ((hq i).2 ⟨_, a2⟩) (witt_subspace_eq_lem_746 τ ψ hψ (hT _ (hq i).1 τ hτ).1 ((hq i).2 (β j)))).trans ?_
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨N, r + 1, polyIdealPrimeDef k w, G, polyIdealPrimeDef k (Sum.elim x w), RingHom.ker_isPrime _, fun P hP j => artin_galois_eq_zero_of_mvpoly_poly_lem_8 (fun c hc => ?_) j, hG,
    fun P hP => ?_, fun z hz h0 => ?_, (le_antisymm (mvpoly_poly_le_lem_284 fun j => val_iff_lem_304 (hw j)) (mvpoly_poly_le_lem_284 core_arithmetic_le_lem_4728)).trans dim, fun P hP h1 => ?_,
    fun L' _ _ y hy a ha hO => ?_, step, scale, fin, fun P hP => ?_, fun τ hτ j j' => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero]
  · rw [prime_iff_lem_40, aeval_bind₁, show (fun i => aeval w (G i)) = fun i => φ (w i) from (funext h_le_hyp_10430).symm, ← comp_aeval_apply,
      prime_iff_lem_40.1 hP, map_zero]
  · obtain ⟨u, u1, rfl⟩ := artin_galois_le_lem_696 (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [core_arithmetic_le_lem_4728 i, artin_galois_eq_lem_2652 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := prime_iff_lem_40.1 (u1 (x := rename Sum.inl P) (prime_iff_lem_40.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (artin_galois_ne_zero_lem_650 i _))
        have := prime_iff_lem_40.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i) ^ (r + 1)) (prime_iff_lem_40.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : k)).infinite_compl.image (smul_left_injective k a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    have := scale _ _ c (fun h => hc (by simp [h])) u1
    rwa [a2, smul_zero] at this
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [prime_iff_lem_40] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (artin_galois_eq_lem_4580 (k := k) (x := y)).artin_galois_eq_lem_8908 (y := w) (hy.symm.trans ideal_eq_lem_316.symm)
    have a0 : up k y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have a1 := artin_galois_mem_lem_608 ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) a0 (artin_galois_mem_lem_262 (adjoin k (Set.range y)).val a0
      (s := ⟨a, ha⟩) (j := 1) fun O h => by rw [pow_one]; exact hO O h)
    rw [show (fun i => ρ.toRingHom (up k y i)) = w from funext hρ] at a1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (mul_one (r + 1) ▸ artin_galois_le_lem_1912 hw a1))
    have a2 : ∑ j, c j • up k y j = ⟨a, ha⟩ := ρ.toRingHom.injective (by
      rw [← hc]; show ρ _ = _; simp [hρ])
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (adjoin k (Set.range y)).val a2
    simp only [map_sum, map_smul] at this
    exact this
  · obtain ⟨p, hp, z, a1, a2⟩ := h.artin_galois_ne_zero_lem_110 hY hd w (b := aeval w P) hP
    refine ⟨p, hp, z, mvpoly_poly_le_lem_130 (hY p hp) (by rintro (i | j); exacts [artin_galois_le_lem_1072 i, a1 j]), mvpoly_poly_le_lem_130 (hY p hp) a1, fun τ hτ j => ?_,
      a2 _ (artin_galois_mem_of_mvpoly_poly_lem_72 a1 P)⟩
    obtain ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hψ τ hτ
    exact artin_galois_eq_lem_7754 (hY p hp) (polynomial_rings_eq_lem_4406 j ▸ witt_subspace_eq_lem_746 τ ψ mvpoly_poly_eq_lem_1986 (hT p hp τ hτ).1 (a1 j)) (a1 j)
  · obtain ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hψ τ hτ
    have polynomial_rings_eq_lem_3516 : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c) := fun c => by simpa using mvpoly_poly_eq_lem_1986 (C c)
    have polynomial_rings_exists_lem_690 : ∀ i, ψ (x i) = x i := fun i => by simpa using mvpoly_poly_eq_lem_1986 (X i)
    have core_arithmetic_le_lem_4402 : ψ (φ (w j / w j')) = φ (ψ (w j / w j')) := convex_measure_eq_lem_3074 (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
      (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, polynomial_rings_eq_lem_3516, φ.commutes]) (fun i i' => by
        show ψ (φ _) = φ (ψ _)
        by_cases h0 : x i' = 0
        · simp [h0]
        have c1 := (map_ne_zero φ).2 h0
        have c2 : MvPolynomial.map τ (F i) * F i' - MvPolynomial.map τ (F i') * F i ∈ polyIdealPrimeDef k x := by_contra fun e => by
          obtain ⟨p, hp, d⟩ := hd _ e
          obtain ⟨d1, c, d2, d3⟩ := hT p hp τ hτ
          refine d (mul_left_cancel₀ ((map_ne_zero τ).2 d2) ?_)
          have core_arithmetic_le_lem_3474 := d3 i
          have combinatorics_graph_eq_lem_3330 := d3 i'
          simp only [map_sub, map_mul, ← mvpoly_poly_eq_lem_416 τ τ (fun _ => rfl) d1, matrix_linear_exists_lem_20] at core_arithmetic_le_lem_3474 combinatorics_graph_eq_lem_3330 ⊢
          linear_combination aeval p (F i') * core_arithmetic_le_lem_3474 - aeval p (F i) * combinatorics_graph_eq_lem_3330
        rw [prime_iff_lem_40, map_sub, map_mul, map_mul, ← mvpoly_poly_eq_lem_1986, ← mvpoly_poly_eq_lem_1986, sub_eq_zero] at c2
        rw [map_div₀, map_div₀, map_div₀, polynomial_rings_exists_lem_690, polynomial_rings_exists_lem_690, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hφ, hφ]
        exact c2.trans (mul_comm _ _)) _ (h.artin_galois_mem_lem_798 hh hl (hw j) (hw j'))
    have c1 := (map_ne_zero φ).2 (li.ne_zero j')
    rw [map_div₀, map_div₀, map_div₀, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_4406, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, h_le_hyp_10430, h_le_hyp_10430] at core_arithmetic_le_lem_4402
    rw [prime_iff_lem_40, map_sub, map_mul, map_mul, ← mvpoly_poly_eq_lem_416 τ ψ polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406, ← mvpoly_poly_eq_lem_416 τ ψ polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406, sub_eq_zero]
    exact core_arithmetic_le_lem_4402.trans (mul_comm _ _)

end
end MatrixLinearNs2160.ArtinGaloisNs2462
