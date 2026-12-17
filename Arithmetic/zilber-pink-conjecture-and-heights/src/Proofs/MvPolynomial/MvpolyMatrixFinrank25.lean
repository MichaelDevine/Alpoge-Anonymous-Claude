import Proofs.Matrix.MatrixDetSubmodule40
import Proofs.MvPolynomial.MvpolyPolyMatrixEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.MvpolyMatrixNs33
open aux_sym_9078 Matrix aux_sym_3620.U.AuxNs4059 aux_sym_3620.aux_sym_5125 Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def aux_sym_2944 (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem aux_eq_lem_4707 {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : AuxNs196 g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (aux_lem_20922 _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : AuxNs196 g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem aux_iff_lem_863 (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 (aux_sym_2944 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ aux_sym_4713 𝔥 := by
  simp only [aux_lem_33201]
  exact forall_congr' fun l => by rw [aux_eq_lem_4707 _ (map_zero l)]; rfl
theorem aux_lem_22315 {q : Fin j → aux_sym_3628 g} (hq : ∀ k, q k ∈ aux_sym_5808 g) (h : aux_sym_5787 𝔥 (aux_sym_3452 q)) : aux_sym_5787 (aux_sym_2944 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (aux_iff_lem_1124 _).1 (h.2.1 _ hA) i, fun A hA => (aux_iff_lem_863 _).2 ?_⟩
  have := h.2.2 _ hA
  rw [aux_eq_lem_10365 hq, toR, aux_eq_lem_4707 _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem aux_sym_2698 {p : Fin j → aux_sym_3628 g} (hp : ∀ k, p k ∈ aux_sym_5808 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (k) : update p i τ k ∈ aux_sym_5808 g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem aux_iff_lem_1641 {p : Fin j → aux_sym_3628 g} (hp : ∀ k, p k ∈ aux_sym_5808 g) {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) :
    τ' ∈ aux_sym_179 (aux_sym_2944 𝔥 i) τ ↔ aux_sym_3452 (update p i τ') ∈ aux_sym_179 𝔥 (aux_sym_3452 (update p i τ)) := by
  have e : aux_sym_822 (aux_sym_3452 (update p i τ')) - aux_sym_822 (aux_sym_3452 (update p i τ)) = φ ℝ (Pi.single i (aux_sym_822 τ' - aux_sym_822 τ)) := by
    rw [aux_eq_lem_10365 (aux_sym_2698 hp h), aux_eq_lem_10365 (aux_sym_2698 hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨aux_mem_lem_1202 (aux_sym_2698 hp h'), e ▸ (aux_iff_lem_863 _).1 a.2⟩, fun a => ⟨h', (aux_iff_lem_863 _).2 (e ▸ a.2)⟩⟩
theorem aux_lem_10209 (aux_sym_1247 : AuxNs459) (δ : Fin j → aux_sym_5458 g) {h_step_36266 : Lie (j * g)} (h : aux_sym_8668 (aux_sym_345 (auxDef_10849 δ).1) 𝔥 h_step_36266) :
    aux_sym_8668 (aux_sym_345 (δ i).1) (aux_sym_2944 𝔥 i) (aux_sym_2944 h_step_36266 i) := fun A => (h _).trans (by
  rw [show aux_sym_345 (auxDef_10849 δ).1 = φ ℚ fun k => aux_sym_345 (δ k).1 from aux_lem_20922 _ _ Int.cast_zero _,
    aux_lem_32661 _ fun k => SymplecticGroup.symplectic_det ((aux_sym_1247 g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem AuxNs334 (f : aux_sym_4831) {M : ℕ} {𝒯} (hl : AuxNs5727 g M 𝒯) {V : Set (aux_sym_3628 g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (aux_sym_3628 g)) (aux_sym_5944 : ∀ a, aux_sym_223 (complexDef_327 M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (aux_sym_9136 M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (aux_sym_9136 M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := aux_sym_5944 a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 aux_sym_838 using this
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := (f.fld_1557 _ _ _ _ _ (f.fld_1549 g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (aux_sym_6119 g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q aux_sym_1323
  obtain ⟨τ, t1, t2⟩ := aux_sym_838 a
  exact t2 ((aux_sym_1492 t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : aux_sym_4831) (aux_sym_3490 : aux_sym_1764) (alg : auxDef_11124) : auxDef_9967 := by
  intro g j M V p k hl hV hp hk h
  have aux_sym_8367 : V ⊆ aux_sym_5808 g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ aux_sym_5808 g := fun i => aux_sym_8367 (hp i)
  have aux_sym_1247 := f.fld_1768
  have ad : ∀ {G : ℕ} {x : aux_sym_3628 G}, x ∈ aux_sym_5808 G → aux_sym_7570 (aux_decl_364 x) x := fun hx => ((aux_sym_3490 _).2.2.2.2 _ hx).1
  have aux_sym_9307 : ∀ {G : ℕ} {x : aux_sym_3628 G} {𝔪}, aux_sym_7570 𝔪 x → aux_sym_5787 𝔪 x := fun hx => ((f.fld_2942 _ _).2.1 _ hx).1
  have h_step_52431 : ∀ i, k ≤ aux_sym_5355 (aux_sym_2944 (aux_decl_364 (aux_sym_3452 p)) i) (p i) := fun i => by
    choose 𝔪 h_step_53203 using fun γ : aux_sym_5458 (j * g) => (f.fld_2676 _ _ ((aux_sym_1247 _).2.1 γ).1).1 (aux_decl_364 (aux_sym_3452 p))
    let Y : aux_sym_5458 (j * g) → aux_sym_3628 g → Prop := fun γ τ => τ ∈ aux_sym_5808 g ∧ aux_sym_7570 (𝔪 γ) (aux_sym_3452 (update p i τ)) ∧
      aux_sym_5355 (𝔪 γ) (aux_sym_3452 (update p i τ)) = sd (aux_sym_3452 p)
    have aux_sym_4386 : ∀ γ τ, Y γ τ → aux_sym_5787 (aux_sym_2944 (𝔪 γ) i) τ := fun γ τ y => by
      simpa using aux_lem_22315 (i := i) (aux_sym_2698 hs y.1) (aux_sym_9307 y.2.1)
    haveI : Countable (AuxNs196 (j * g) ℤ) := inferInstanceAs (Countable (aux_sym_6975 (j * g) → aux_sym_6975 (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := AuxNs334 f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 (aux_sym_2944 (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (aux_sym_4386 _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.fld_2942 _ _).2.1 _ (ad (aux_mem_lem_1202 hs))
        obtain ⟨-, -, aux_sym_8407, -, aux_sym_6691⟩ := ((f.fld_2676 _ _ ((aux_sym_1247 _).2.1 γ).1).2.2 _ _ (h_step_53203 γ)).2.2 x hx.1
        rw [← (aux_sym_1247 _).1, ← e] at aux_sym_8407 aux_sym_6691
        have y : Y γ τ := ⟨aux_sym_8367 hτ, aux_sym_8407 ((a x).1 hx), aux_sym_6691.trans ((f.fld_700 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (aux_iff_lem_1641 hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (aux_eq_lem_2299 aux_sym_1247 τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (aux_sym_4386 γ τ₁ y) c).trans_eq ((f.fld_700 _ _ _ (aux_sym_4386 γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (aux_iff_lem_1641 hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.fld_700 _ _ _ (aux_sym_9307 y.2.1)).2.1 _ w
    have aux_sym_1855 : complexDef_601 (aux_sym_345 (auxDef_10849 (update 1 i δ)).1) (aux_sym_3452 (update p i τ₂)) = aux_sym_3452 p := by
      rw [← (aux_sym_1247 _).1, aux_eq_lem_2279 aux_sym_1247 _ (aux_sym_2698 hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact aux_eq_lem_2299 aux_sym_1247 _
    obtain ⟨c₁, c₂, -⟩ := (f.fld_2676 _ _ ((aux_sym_1247 _).2.1 (auxDef_10849 (update 1 i δ))).1).2.1 _ w.1
    rw [aux_sym_1855] at c₁ c₂
    have le : aux_decl_364 (aux_sym_3452 (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.fld_700 _ _ _ n₂).2.2.2.1 _ (aux_sym_9307 (ad w.1))).1.1 ((((f.fld_700 _ _ _ (aux_sym_9307 (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, aux_sym_7129 le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := aux_lem_10209 (i := i) aux_sym_1247 _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.fld_2676 _ _ ((aux_sym_1247 _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (aux_sym_1247 _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(aux_iff_lem_863 _).2 (r ⟨(aux_iff_lem_863 _).1 hX.1,
      (aux_iff_lem_1886 (aux_sym_2698 hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(aux_sym_4713 (aux_sym_2944 (aux_decl_364 (aux_sym_3452 p)) i) ⊓ aux_sym_19 (p i)) ≤ finrank ℝ ↥(aux_sym_4713 (aux_decl_364 (aux_sym_3452 p)) ⊓ aux_sym_19 (aux_sym_3452 p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (aux_iff_lem_1886 hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (aux_injective_lem_321 _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ aux_sym_4713 (aux_decl_364 (aux_sym_3452 p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (aux_iff_lem_863 _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (h_step_52431 i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem aux_lem_12508 (f : aux_sym_4831) (aux_sym_3490 : aux_sym_1764) (alg : auxDef_11124) : auxDef_3026 := fun _ => low f aux_sym_3490 alg

end aux_sym_3620.U.MvpolyMatrixNs33
