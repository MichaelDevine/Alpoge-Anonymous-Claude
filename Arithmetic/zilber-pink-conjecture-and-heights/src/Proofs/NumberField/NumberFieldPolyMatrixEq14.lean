import Proofs.Matrix.MatrixFinrankSubmoduleEq12
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank29

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField
variable {g r : ℕ}

lemma eq_of_complex_lem_200 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_638 y = aux_sym_638 x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [aux_sym_638, mul_div_mul_left _ _ s0]
lemma of_complex_lem_926 {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : aux_sym_638 y = aux_sym_638 x) : aux_sym_5591 x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [aux_sym_638, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma eq_of_ring_hom_complex_lem_67 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.AuxNs39 X θ σ p p') :
    aux_sym_638 (θ p') = fun i => σ (aux_sym_638 (θ p) i) := by
  rw [eq_of_complex_lem_200 h.2.2]; ext i; simp [aux_sym_638]
lemma of_ring_hom_complex_lem_41 {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : aux_sym_3628 (g + r)}
    (h : F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T') : F.AuxNs39 (aux_sym_10858 g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.aux_sym_82 h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [AuxNs462.θ, aux_sym_176, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma aux_eq_lem_630 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = aux_sym_7288.aux_sym_9820 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [aux_sym_7288.aux_sym_9820, ← aux_sym_9078.aux_sym_6397.aux_lem_5761]; congr 1; push_cast; field_simp; norm_num

def aux_sym_5202 (S : aux_sym_3628 r) (o : aux_sym_6554 r) : ℂ := (fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (aux_sym_317 o j : ℂ)
lemma complex_eq_lem_292 (S : AuxNs4330 r ℚ) (m : aux_sym_9930 r) : aux_sym_5202 (S.map (Rat.cast : ℚ → ℂ)) (some m) = aux_sym_7848 S m := by
  simp only [aux_sym_5202, aux_sym_7848, aux_sym_317, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma aux_eq_lem_5350 (S S' : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_5202 (S + S') o = aux_sym_5202 S o + aux_sym_5202 S' o := by simp [aux_sym_5202, add_mulVec]
lemma eq_of_complex_lem_713 (c : ℂ) (S : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_5202 (c • S) o = c * aux_sym_5202 S o := by simp [aux_sym_5202, smul_mulVec]
lemma aux_eq_zero_lem_655 (S : aux_sym_3628 r) : aux_sym_5202 S none = 0 := by simp [aux_sym_5202, aux_sym_317, dotProduct]
lemma aux_eq_lem_13636 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (M : ℕ) {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r}
    (hS : S ∈ aux_sym_9204 ℂ 𝔲) (k : aux_sym_3063 g r M) : aux_sym_2832.co M (T + aux_sym_161 g S) k = aux_sym_2832.co M T k * ex (aux_sym_5202 S k.1 / 2) := by
  have aux_sym_4960 : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.fld_558 g r).1 T hT
  obtain ⟨m, e1, e2, aux_sym_7858, -⟩ := (l.fld_558 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ (s.add aux_sym_4960)
  rw [e S, (((aux_sym_8407 g r).1 _ m).2.2.2 M k).1, (((aux_sym_8407 g r).1 _ hT).2.2.2 M k).1, e1, e2, aux_sym_7858, mul_assoc, ← aux_sym_9078.aux_sym_6397.aux_lem_32162]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (aux_eq_lem_5350 _ _ _)
lemma aux_lem_8156 {S : AuxNs4330 r ℚ} (h : S.IsSymm) (z : ∀ m, aux_sym_7848 S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [aux_sym_7848, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j aux_sym_9412 => by
    have := z ⟨(i, j), aux_sym_9412.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, aux_sym_9412.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [aux_sym_7848, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma finset_exists_lem_17 {𝔲 : Sub r} (hu : aux_sym_9860 𝔲) : ∃ s : Finset (aux_sym_9930 r), Function.Bijective fun (S : 𝔲) (m : s) => aux_sym_7848 S.1 m.1 := by
  classical
  let f : aux_sym_9930 r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => aux_sym_7848 S.1 m
      map_add' := fun a b => by simp [aux_sym_7848, add_mulVec]
      map_smul' := fun c a => by simp [aux_sym_7848, smul_mulVec] }
  obtain ⟨κ, a, aux_sym_5436, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a aux_sym_5436
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (aux_lem_8156 (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ aux_sym_5436, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem aux_lem_5195 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯)
    {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, AuxStruct196 M 𝔲 T ∧
      ∀ (k : AuxStruct297) [NumberField k], aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ (aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T))).ncard ≤ n := by
  classical
  have hu : aux_sym_9860 𝔲 := D.symm
  have aux_sym_9404 := b.aux_sym_9596 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := finset_exists_lem_17 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ aux_sym_9204 ℂ 𝔲, ∀ m', aux_sym_5202 S (some m') = ∑ m : s, aux_sym_5202 S (some m.1) * aux_sym_7848 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', aux_sym_7848 (∑ m : s, aux_sym_7848 A m.1 • e m).1 m' = ∑ m : s, aux_sym_7848 A m.1 * aux_sym_7848 (e m).1 m' := fun m' => by
        simp [aux_sym_7848, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, aux_sym_7848 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, aux_sym_7848 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [complex_eq_lem_292]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [aux_sym_5202]
    | add x y _ _ a b => simp only [aux_eq_lem_5350, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [eq_of_complex_lem_713, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × aux_sym_9930 r, (aux_sym_7848 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : aux_sym_6554 r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (aux_sym_9404.off p hp).2
  let t : s → ℂ := fun m => Complex.log (aux_sym_2832.co M p (none, cc none) / aux_sym_2832.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : aux_sym_3628 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ aux_sym_9204 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T = _ := fun T h => (((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have aux_sym_4469 : p + aux_sym_161 g S ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have aux_sym_1104 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : aux_sym_2832.co M (p + aux_sym_161 g S) (none, cc none) ≠ 0 := by
    rw [aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_zero_lem_655, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, aux_sym_2832.co M (p + aux_sym_161 g S) (some m, cc (some m)) = aux_sym_2832.co M (p + aux_sym_161 g S) (none, cc none) := fun m hm => by
    have : aux_sym_5202 S (some m) = t ⟨m, hm⟩ := by
      have : aux_sym_5202 S (some m) = ∑ a : s, t a * aux_sym_5202 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, aux_sym_5202, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, complex_eq_lem_292, show ∀ a : s, aux_sym_7848 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_lem_13636 l b.hB1 M hu hp hS, aux_eq_zero_lem_655, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ aux_sym_1104,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, aux_sym_4469, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := aux_sym_4469.1
  generalize p + aux_sym_161 g S = T at n0 n1 hk hT ⊢
  have sub : aux_sym_8668 k (aux_sym_638 (aux_sym_2832.co M T)) ⊆ (fun ω : aux_sym_6554 r → ℂ => aux_sym_638 fun i : aux_sym_3063 g r M => aux_sym_2832.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, aux_sym_4629⟩ := b.aux_sym_1388 g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (hσ _ (by rw [aux_sym_9078.aux_sym_9820, aux_eq_lem_630 hg.aux_sym_5190.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' aux_sym_4629.2.1).1 (of_complex_lem_926 (D.aux_sym_82 hT)
      ((eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629)).trans (funext fun i => hσ _ (hk i))))
    have e2 := eq_of_ring_hom_complex_lem_67 aux_sym_4629
    rw [e1, eq_of_complex_lem_200 (((aux_sym_9404.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (aux_eq_lem_13636 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (aux_sym_5202 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [aux_eq_zero_lem_655, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (aux_sym_5202 S' (some m.1) * aux_sym_7848 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [aux_sym_638, n1 _ m.2, aux_eq_zero_lem_655, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (aux_sym_7848 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × aux_sym_9930 r => (aux_sym_7848 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : aux_sym_5202 S' (some m.1) = 2 * n := mul_left_cancel₀ aux_sym_1104 (by linear_combination hn)
      have d : ((aux_sym_7848 (e m).1 m' : ℚ) : ℂ) * (aux_sym_7848 (e m).1 m').den = (aux_sym_7848 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (aux_sym_7848 (e m).1 m')
      exact ⟨n * w * (aux_sym_7848 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * aux_sym_5202 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (aux_sym_638 (aux_sym_2832.co M T) i) := (G.f.fld_2850 k.toSubfield (aux_sym_9078.aux_sym_6397.of_subfield_complex_lem_3 _ fun a h => aux_sym_9078.aux_sym_6397.of_complex_lem_325 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end aux_sym_2832.aux_sym_7288
