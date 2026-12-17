import Proofs.Matrix.MatrixRingHomComplexEq10

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345 aux_sym_5458 AuxNs1460)
open aux_sym_2832 (aux_sym_7858 aux_sym_358 AuxNs3229 aux_decl_405)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

theorem AuxNs334 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem aux_lem_5527 {N : ℕ} {γ γ' : aux_sym_5527 n} (h : aux_sym_7426 (ZMod N) γ = aux_sym_7426 (ZMod N) γ') : aux_sym_2711 N (γ⁻¹ * γ').1 1 := fun i j => by
  have := aux_eq_lem_4990 (R := ZMod N) γ⁻¹ γ'
  rw [← h, (aux_eq_lem_10532 γ).2, ← aux_eq_lem_9070] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem aux_lem_7113 {γ γ' : aux_sym_5527 n} (h : auxDef_4889 D μ₀ (γ.1.map Int.cast)) (h' : auxDef_4889 D μ₀ (γ'.1.map Int.cast)) :
    auxDef_4889 D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := aux_eq_lem_10532 (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from aux_eq_lem_4990 γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (aux_sym_10576.aux_decl_130 h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : aux_sym_5046 n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (aux_sym_7426 ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def aux_decl_973 (M : ℕ) : Subgroup (aux_sym_5527 n) where
  carrier := {γ | ∃ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ B.D.aux_sym_5807 M, AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [aux_sym_1641, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [aux_eq_lem_4341, show aux_sym_5088 _ = _ from aux_eq_lem_9070, show aux_sym_5088 _ = _ from aux_eq_lem_9070]; exact aux_sym_9384 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.aux_decl_130 (aux_eq_lem_13438 β).2 (aux_lem_692 δ).2 (aux_lem_692 _).1⟩
variable (a : AuxStruct182) (h₀ : μ₀ ∈ aux_sym_8060 D)
include a
theorem complex_iff_lem_72 (m : μ ∈ aux_sym_94 D μ₀) {z} : z ∈ AuxNs6218.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), μ + s ∈ aux_sym_94 D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := aux_sym_653 e m
  have k : ∀ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)), aux_sym_3042 ℂ e.α *ᵥ (I • (μ + s)) = aux_sym_135 (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, aux_decl_67 e (aux_lem_7323 o), add_zero]
  constructor
  · rintro ⟨⟨aux_sym_7014, aux_sym_619⟩, -, aux_sym_2634⟩
    obtain ⟨s, o, hs⟩ := (complex_eq_lem_468 e).le aux_sym_619
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have aux_sym_6603 : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.aux_decl_311 z - B.aux_decl_311 (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) aux_sym_2634
      simpa [AuxNs6218.aux_decl_311, aux_sym_2902.aux_sym_297, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (complex_lem_30 e).2 ⟨⟨aux_sym_7014, aux_sym_6603 ▸ x.2⟩, by rw [k _ o, aux_sym_6603], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := aux_sym_653 e m'
    have w : (e.σ (μ + s)).1 ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (complex_eq_lem_468 e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.fld_1691 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.aux_sym_4960.1).2.2.2.subset w
    refine ⟨w, (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [AuxNs6218.aux_decl_311, AuxNs6218.aux_decl_311, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show aux_sym_358 (e.σ (μ + s)).1 = aux_sym_358 (e.σ μ).1 by rw [hS]; ext; simp [aux_sym_358, aux_sym_2832.aux_sym_161], sub_self]
    exact zero_mem _
theorem aux_sym_175 (x : AuxStruct44) : auxDef_14198 := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine aux_sym_6693 (aux_lem_9112 (a.b.fld_134 g) (aux_decl_209 e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.aux_sym_9596 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ aux_sym_2832.aux_sym_5353 g r M → AuxNs3229 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, ∀ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ B.D.aux_sym_5807 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.aux_sym_6874 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := aux_decl_695 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.aux_sym_6874 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, e.σ μ' ∈ AuxNs6218.aux_sym_1032 M {e.σ μ} ↔ ∃ γ ∈ aux_decl_973 e M, μ' = aux_sym_3042 ℂ (aux_sym_5088 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.fld_164 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.fld_1768 _).1]
        rw [← ((a.l.aux_sym_8447 g r _ (aux_sym_653 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (aux_eq_lem_13438 β).2, ((a.G.f.fld_1768 _).2.2.1 _).1])
        (by simp only [w, aux_sym_47]; rw [mulVec_mulVec, (aux_eq_lem_10532 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(aux_eq_lem_13438 β).1, (aux_lem_692 δ).1] at this
      obtain ⟨γ, rfl⟩ := aux_eq_lem_15875 i i' this.aux_sym_62
      have v := R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, aux_eq_lem_14818 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨aux_decl_973 e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.aux_decl_416 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := AuxNs334 (Q := fun γ => ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧
      AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)) (fun γ _ => aux_sym_7426 (ZMod N) γ) fun γ i γ' i' h => l _ (aux_lem_7113 i i') (by simpa using aux_lem_7113 i' i) (aux_lem_5527 h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 aux_sym_838 using fun (γ : aux_sym_5527 n) (h : ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧
      AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := AuxNs334 (Q := (· ∈ aux_decl_973 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), aux_sym_7426 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, aux_lem_5527 (congrArg Prod.snd h)⟩, by
        rw [aux_sym_1641, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _]
        exact ((aux_sym_838 γ i).aux_decl_130 (aux_eq_lem_13438 _).2 (aux_lem_692 _).2 (aux_lem_692 _).1).mul (aux_sym_838 γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [aux_eq_lem_12438]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [aux_eq_zero_lem_1359, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      aux_eq_zero_lem_1359, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (complex_iff_lem_72 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, complex_eq_lem_172 e a m h₀ (aux_lem_7323 o), ← aux_eq_lem_12438]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, complex_eq_lem_172 e a m h₀ (aux_lem_7323 o), ← aux_eq_lem_12438] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.aux_sym_8472 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← eq_of_matrix_lem_643, (aux_lem_692 γ).2, aux_eq_lem_9661, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (complex_iff_lem_72 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end AuxNs1671.aux_sym_7646
