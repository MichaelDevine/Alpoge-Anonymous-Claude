module
public import Proofs.Sheaf.SheafNumberFieldKaehler
public import Proofs.Scheme.SchemeNumberFieldAlgHom2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4306

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {g g' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : aux_sym_6190 g t) : aux_sym_6190 g' t := by
  obtain ⟨H, hH, hb, he⟩ := ht
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private theorem aux_sym_3880 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : g ≤ g') (hx : AuxNs6360 g w x) : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, he⟩ := hx
  exact ⟨a, b, aux_sym_6714 h ha, aux_sym_6714 h hb, aux_sym_8036, he⟩

private theorem aux_sym_9639 {g g' : ℕ} {P : aux_sym_4157.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : auxDef_4018 g P T) : auxDef_4018 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => aux_lem_7501 h (hP.2.2.1 b),
    fun j => aux_sym_6714 h (hP.2.2.2 j)⟩

private theorem of_sheaf_number_field_lem {k : Type} [Field k] [NumberField k] {V : AuxNs4306 k}
    {D : V.X.IdealSheafData} {g g' : ℕ} {d : V.AuxNs484 D} {T : Fin V.dim → Fin (V.M + 1)}
    {N : ℕ} {ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]} (h : g ≤ g') (hs : kaehlerDef_7 g d T ω) :
    kaehlerDef_7 g' d T ω := by
  obtain ⟨h₁, h₂, ⟨t, ht, u, hu, hD⟩, h₄⟩ := hs
  refine ⟨aux_sym_9639 h h₁, h₂.trans h,
    ⟨t, ht.trans h, u, fun l => aux_sym_3880 h (hu l), hD⟩, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := h₄ i
  exact ⟨f, aux_sym_3880 h hf, he⟩

private theorem aux_lem_33502 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite := by
  classical
  let f : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ :=
    fun H m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  refine Set.Finite.of_finite_image (f := f)
    ((Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    rw [Set.mem_univ_pi]
    intro m
    set c := H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc : c.natAbs ≤ 2 ^ e := by
      by_cases hm : (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hH.2
      · simp [c, MvPolynomial.notMem_support_iff.mp hm]
    have habs : |c| ≤ 2 ^ e := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro H₁ h₁ H₂ h₂ heq
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun heq fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      simpa [f] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : ∀ H : MvPolynomial σ ℤ, aux_sym_388 e H → H.coeff m = 0 := fun H hH =>
        coeff_eq_zero_of_totalDegree_lt (hH.1.trans_lt (hi.trans_le
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 (by omega)))))
      rw [hlt _ h₁, hlt _ h₂]

private theorem aeval_ne_zero_lem_28 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  intro h
  have aux_sym_5060 : H.map (algebraMap ℤ ℚ) = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [aeval_map_algebraMap]; exact h)
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [aux_sym_5060]; simp))

private theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : σ → A) (H : MvPolynomial σ ℤ) : f (aeval x H) = aeval (fun i => f (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eq_of_sheaf_number_field_lem {k : Type} [Field k] [NumberField k]
    {V : AuxNs4306 k} {D : V.X.IdealSheafData} (d : V.AuxNs484 D)
    (T : Fin V.dim → Fin (V.M + 1)) :
    (d.aux_sym_163.x ∘ fun l => auxDef_9682 (T l)) = fun l => V.coord (T l) / V.coord 0 := by
  funext l
  have h₁ : (⟨2 * (T l : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = T l :=
    Fin.ext (by change 2 * (T l : ℕ) / 2 = _; omega)
  have h₂ : 2 * (T l : ℕ) % 2 = 0 := by omega
  simp only [Function.comp, AuxNs484.aux_sym_163, aux_sym_3969, numberFieldAlgHomDef_18, auxDef_9682, h₂, pow_zero, mul_one]
  rw [h₁]

theorem aux_lem_5478 : auxDef_6530 := by
  classical
  intro hS G hG k _ _ V D hD a N ω hω r ε hε
  obtain ⟨g₀, d, T, h_step_55126⟩ := hS k V D hD (N + 1) ω
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set g := g₀ + a + n with hg
  have aux_sym_2965 : kaehlerDef_7 g d T ω := of_sheaf_number_field_lem (by omega) h_step_55126
  set E : ℕ := ∑ j ∈ Finset.range (r + 1), G (g + j) with hE
  have hGE : ∀ j ≤ r, G (g + j) ≤ E := fun j hj =>
    Finset.single_le_sum (f := fun j => G (g + j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hind : AlgebraicIndependent ℚ fun l => V.coord (T l) / V.coord 0 := by
    rw [← eq_of_sheaf_number_field_lem d T]
    exact aux_sym_2965.1.2.1
  set S := (aux_lem_33502 E (Fin V.dim)).toFinset.filter (· ≠ 0) with h_step_38171
  set Φ : V.K := ∏ H ∈ S, aeval (fun l => V.coord (T l) / V.coord 0) H with h_step_8332
  have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    aeval_ne_zero_lem_28 hind (Finset.mem_filter.1 hH).2
  set A : Set V.K := insert Φ⁻¹ (Set.range fun i => V.coord i / V.coord 0) with h_step_53407
  have h_step_8593 : (Algebra.adjoin ℚ A).FG :=
    ⟨insert Φ⁻¹ (Finset.univ.image fun i => V.coord i / V.coord 0), by simp [h_step_53407]⟩
  obtain ⟨Z, aux_sym_5944, hreg⟩ := aux_lem_2908 k V _ h_step_8593
  refine ⟨Z, E, aux_sym_5944, ?_⟩
  intro F _ _ _ hr P h_step_8033 h_step_49761 y z hy hz
  have h_step_11615 : ∀ f ∈ A, AuxNs1037 P.pt f := fun f hf => hreg P.pt h_step_8033 f (Algebra.subset_adjoin hf)
  choose s hs using fun i => h_step_11615 _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := h_step_11615 Φ⁻¹ (Set.mem_insert _ _)
  obtain ⟨w, c, hw, hc, ⟨j, hj⟩, hyc⟩ := id hy
  have inj := IsFractionRing.injective (V.X.presheaf.stalk P.pt) V.K
  have hc₀ : algebraMap _ V.K (c 0) ≠ 0 := fun h => V.aux_sym_10820 0 (by rw [hc 0, h, zero_smul])
  have hcs : ∀ i, c i = s i * c 0 := fun i => inj (by
    rw [map_mul, hs i]
    change _ = V.coord i / V.coord 0 * _
    rw [hc i, hc 0, smul_eq_mul, smul_eq_mul]
    field_simp)
  have h_step_22970 : IsUnit (c 0) := isUnit_of_mul_isUnit_right (hcs j ▸ hj)
  set ψ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
    with h_step_40154
  have h_step_55909 : ∀ i, y i = ψ (c i) := fun i => hyc i
  have hy₀ : y 0 ≠ 0 := by
    rw [h_step_55909 0]
    exact (map_ne_zero P.iso).2 (h_step_22970.map (V.X.residue P.pt).hom).ne_zero
  have aux_sym_3988 : ∀ i, ψ (s i) = y i / y 0 := fun i => by
    rw [eq_div_iff hy₀, h_step_55909 i, h_step_55909 0, hcs i, map_mul]
  have hr₀ : 0 < finrank k F := Module.finrank_pos
  rcases hG g k V D d T a N ω hD hω (by omega) ⟨aux_sym_2965.1, aux_sym_2965.2.1, aux_sym_2965.2.2.2⟩ F P h_step_49761 y z hy hz hy₀
    with hex | hle
  · exfalso
    obtain ⟨H, h_step_265, h_step_53716, h_step_21811⟩ := hex
    have h_step_8873 : H ∈ S := Finset.mem_filter.2
      ⟨(aux_lem_33502 _ _).mem_toFinset.2 (aux_sym_6714 (hGE _ hr) h_step_53716), h_step_265⟩
    have h_step_27462 : Φ = algebraMap _ V.K (∏ H ∈ S, aeval (fun l => s (T l)) H) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun H _ => ?_
      rw [aeval_eq_of_mvpoly_ring_hom_lem_11]
      simp only [hs]
    have hq : ψ (aeval (fun l => s (T l)) H) = 0 := by
      rw [aeval_eq_of_mvpoly_ring_hom_lem_11]
      simp only [aux_sym_3988]
      exact h_step_21811
    have hQ : ¬ IsUnit (∏ H ∈ S, aeval (fun l => s (T l)) H) := fun hu =>
      ((isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ h_step_8873) hu).map ψ).ne_zero hq
    apply hQ
    refine isUnit_iff_exists_inv.2 ⟨p, inj ?_⟩
    rw [map_mul, ← h_step_27462, hp, mul_inv_cancel₀ hΦ, map_one]
  · beta_reduce at hle
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      have h₁ : 1 < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
      have h₂ : (n : ℝ) ≤ g + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh : 0 ≤ Height.logHeight y / finrank k F :=
      div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have h_step_44704 : (G (g + finrank k F) : ℝ) ≤ E := by exact_mod_cast hGE _ hr
    have := mul_le_mul_of_nonneg_right (add_le_add_left hε' (a : ℝ)) hh
    linarith

end aux_sym_5167.V.aux_sym_956
