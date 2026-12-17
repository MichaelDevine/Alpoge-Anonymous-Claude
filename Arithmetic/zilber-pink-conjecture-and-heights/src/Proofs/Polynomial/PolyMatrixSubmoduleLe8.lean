import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixDetTrace36

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top.AuxNs6326
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_4804 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem aux_le_lem_8916 (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (E : AuxStruct54) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : aux_sym_5898 E.n) X,
    (∀ U ∈ [A, B, G, H], E.aux_sym_5787 U y ∧ ∃ N ≤ X + N₀, E.AuxNs313 U N) → E.aux_sym_5787 ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.AuxNs313 ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := aux_sym_3555 E
  obtain ⟨a, ha⟩ := aux_sym_10448 E
  choose C1 h1 using fun P : aux_sym_5527 E.n => aux_sym_463.aux_sym_1650 aux_sym_2767 P hc
  obtain ⟨k, hk⟩ := aux_decl_11 (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], AuxNs4273 (U.map (aux_sym_5088 γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1 (aux_sym_122.aux_lem_17073 g d)).1 (by gcongr)
  have aux_sym_1850 : ∀ x, (aux_sym_5088 γ⁻¹).mulVecLin ((aux_sym_5088 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (aux_eq_lem_10532 (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (aux_decl_213 (aux_decl_213 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective aux_sym_1850)] at s'
  obtain ⟨N, nb, aux_sym_9054⟩ := (ha _ _ s').1 _ (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  have := aux_sym_122.aux_lem_17073 (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 aux_sym_9054
  rw [← Submodule.map_comp, show (aux_sym_5088 γ⁻¹).mulVecLin ∘ₗ (aux_sym_5088 γ).mulVecLin = LinearMap.id from LinearMap.ext aux_sym_1850,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : AuxStruct54} {U : aux_sym_5898 D.n} {V : aux_sym_5898 D'.n} {y : aux_sym_3583 D.n ℝ} {y' : aux_sym_3583 D'.n ℝ} {W : Submodule ℚ (aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ)} {N : ℕ}
theorem aux_iff_lem_1782 : D.aux_sym_5787 U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [aux_sym_5787, aux_lem_33201, aux_eq_lem_3564]
def aux_decl_188 (W : Submodule ℚ (aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ)) : aux_sym_5898 (aux_sym_2382 D D').n := W.map (linearMapDef_122 ℚ)
theorem aux_sym_3131 : Function.Injective (linearMapDef_122 ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((aux_iff_lem_1301 _ _ _ _).1 e)
theorem eq_of_submodule_lem_17 (W' : Submodule ℚ (aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ)) : aux_decl_188 W ⊔ aux_decl_188 W' = aux_decl_188 (W ⊔ W') := (Submodule.map_sup W W' (linearMapDef_122 ℚ)).symm
theorem eq_of_submodule_lem_57 (W' : Submodule ℚ (aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ)) : aux_decl_188 W ⊓ aux_decl_188 W' = aux_decl_188 (W ⊓ W') := (Submodule.map_inf (linearMapDef_122 ℚ) aux_sym_3131).symm
theorem aux_lem_16072 (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 W) (aux_sym_5035 y y') := by
  have e : ∀ a b (q : aux_sym_3583 D.n ℚ × aux_sym_3583 D'.n ℚ), linearMapDef_122 ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (aux_sym_1102 D.L D'.L) ℚ (aux_sym_5035 a b) *ᵥ aux_sym_5035 q.1 q.2 := fun a b q => by rw [aux_eq_lem_1883, aux_eq_lem_2886]; rfl
  refine aux_iff_lem_1782.2 ⟨(aux_iff_lem_1557 y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (aux_sym_1102 D.L D'.L) ℚ u *ᵥ aux_sym_5035 q.1 q.2) (aux_eq_lem_10637 y y' φ).symm)⟩
theorem prod_lem_87 (h : D.aux_sym_5787 U y) (h' : D'.aux_sym_5787 V y') : (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 (U.prod V)) (aux_sym_5035 y y') :=
  aux_lem_16072 h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(aux_iff_lem_1782.1 h).2.2 _ a.1 φ, (aux_iff_lem_1782.1 h').2.2 _ a.2 φ⟩
theorem aux_eq_lem_15698 (a : aux_sym_3583 D.n ℤ) (a' : aux_sym_3583 D'.n ℤ) : aux_sym_7755 (aux_sym_5035 a a') = aux_sym_5035 (aux_sym_7755 a) (aux_sym_7755 a') := aux_eq_lem_10637 a a' Int.cast
theorem aux_lem_10062 (a b : aux_sym_3583 D.n ℤ) (a' b' : aux_sym_3583 D'.n ℤ) (x x') :
    ((N : ℚ) • aux_sym_7755 (aux_sym_5035 a a') - aux_sym_7755 (aux_sym_5035 b b')) ⬝ᵥ aux_sym_9261 (aux_sym_1102 D.L D'.L) ℚ *ᵥ aux_sym_5035 x x' =
      ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 b) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x + ((N : ℚ) • aux_sym_7755 a' - aux_sym_7755 b') ⬝ᵥ aux_sym_9261 D'.L ℚ *ᵥ x' := by
  simp only [aux_eq_lem_15698, aux_eq_lem_12990, aux_eq_lem_2886, sub_dotProduct, smul_dotProduct, aux_eq_lem_12788, smul_eq_mul]
  ring
theorem aux_lem_10846 (h : (aux_sym_2382 D D').AuxNs313 (aux_decl_188 (U.prod V)) N) : D.AuxNs313 U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (aux_sym_5035 a 0)
  obtain ⟨b, b', rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) b
  refine ⟨b, ((aux_iff_lem_1301 _ _ _ _).1 (e.trans (aux_eq_lem_15698 b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (aux_lem_10062 a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem aux_lem_10948 (h : D'.AuxNs313 V N) : (aux_sym_2382 D D').AuxNs313 (aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨aux_sym_5035 0 b, ⟨(aux_sym_7755 0, aux_sym_7755 b), ⟨funext fun _ => Int.cast_zero, m⟩, (aux_eq_lem_15698 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (aux_lem_10062 a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem aux_lem_24617 : D.Sub (D.aux_sym_5619 U) := fun a ha b hb => aux_iff_lem_1823.2 fun x hx => by
  rw [aux_sym_211, aux_iff_lem_1823.1 ha x hx, aux_iff_lem_1823.1 hb x hx, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
theorem aux_mem_lem_1715 (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0) : y ∈ aux_sym_4713 (D.aux_sym_5619 U) := aux_lem_33201.2 fun φ => aux_iff_lem_1823.2 fun x hx => by
  rw [aux_eq_lem_10312, ← aux_eq_lem_3564, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem aux_sym_7266 (aux_sym_3555 : auxDef_12687) (aux_sym_2767 : auxDef_1901) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) : auxDef_12990 := fun D D' α z aux_sym_4565 => by
  have aux_sym_1028 : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, aux_sym_4565.lie, mulVec_mulVec]
  have aux_sym_4812 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.aux_decl_364 z := aux_lem_33201.1 (aux_iff_lem_1676.2 fun _ => And.right)
  have aux_sym_1303 : ∀ t ∈ D'.aux_decl_364 z, ∀ t' ∈ D'.aux_decl_364 z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    aux_sym_4565.aux_sym_5619.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.aux_decl_364 z ≤ D'.aux_sym_5619 (LinearMap.range α.mulVecLin) := sInf_le ⟨aux_lem_24617, aux_mem_lem_1715 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← eq_of_matrix_lem_481, mulVec_mulVec, aux_sym_4565.aux_sym_5619.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.aux_decl_364 z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => aux_iff_lem_1823.1 (l a) _ ⟨x, rfl⟩
  generalize D'.aux_decl_364 z = T at aux_sym_4812 aux_sym_1303 cm
  have aux_sym_6691 : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, cm x t' b, aux_sym_1303 t a t' b, aux_eq_lem_10312 t, cm x' t a, aux_sym_1028, neg_zero, add_zero,
      add_zero, add_zero]
  have aux_sym_4184 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (aux_sym_4062 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← eq_of_matrix_linear_map_lem_13]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have h_step_42480 : ∀ y ∈ D.X, D.aux_sym_7570 (D.aux_sym_5619 K) y := fun y h => ⟨h, aux_lem_24617, aux_mem_lem_1715 fun x hx => aux_sym_4565.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 α.mulVecLin.graph) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) ∧
      (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod T)) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) ∧
      (aux_sym_2382 D D').aux_sym_5787 (aux_decl_188 ((D.aux_sym_5619 K).prod (⊥ : aux_sym_5898 D'.n))) (aux_sym_5035 y (aux_sym_4062 α *ᵥ y + z)) := fun y h => by
    have h' := aux_sym_4565.mem y h
    refine ⟨aux_lem_16072 h h' (fun p a q b => ?_) fun q b φ => ?_, prod_lem_87 (aux_sym_122.aux_lem_18342 h) (aux_iff_lem_1782.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), prod_lem_87 (aux_lem_4423 (h_step_42480 y h)) (aux_sym_122.aux_lem_18342 h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (aux_sym_1028 _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, aux_sym_4184]; simpa only [add_zero, mulVecLin_apply] using aux_sym_6691 (φ ∘ y) q.1 _ (aux_sym_4812 φ) 0 T.zero_mem
    · rw [aux_sym_1303 t a t' b]; exact zero_mem _
    · rw [aux_sym_4184, aux_sym_5935, add_mulVec, cm _ t a, aux_sym_1303 _ (aux_sym_4812 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨aux_sym_10678, d1⟩ := (aux_sym_10256 _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (aux_sym_10256 _ _ _ aux_sym_6544).1
  obtain ⟨aux_sym_5246, d3⟩ := (aux_sym_10256 _ _ _ aux_sym_1186).1
  obtain ⟨k, hk⟩ := aux_le_lem_8916 aux_sym_3555 aux_sym_2767 lv aux_sym_6849 (aux_sym_2382 D D') (aux_sym_10678 + N2 + aux_sym_5246)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, aux_sym_6544, aux_sym_1186⟩ := no y h
  let U := D.aux_sym_5619 K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact aux_sym_6691 x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_step_6638 : D.aux_sym_7570 U y := ⟨h, fun x hx x' hx' => ⟨aux_lem_24617 x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 (h_step_42480 y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (aux_sym_4184 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (aux_lem_33201.1 a1.2.2 φ)) (Submodule.mem_sup_right (aux_sym_4812 φ))⟩⟩
  have e : (aux_decl_188 α.mulVecLin.graph ⊔ aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod V) ⊔ aux_decl_188 ((⊥ : aux_sym_5898 D.n).prod T)) ⊓ aux_decl_188 ((D.aux_sym_5619 K).prod ⊥) =
      aux_decl_188 (U.prod ⊥) := by
    rw [eq_of_submodule_lem_17, eq_of_submodule_lem_17, eq_of_submodule_lem_57]
    refine congrArg aux_decl_188 (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := prod_lem_87 (aux_lem_4423 h_step_6638) (aux_sym_122.aux_lem_18342 a1.1)
  rw [← e] at o
  obtain ⟨N, nb, aux_sym_9054⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, aux_sym_10678, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨prod_lem_87 (aux_sym_122.aux_lem_18342 h) (aux_lem_4423 a1), N', by omega, aux_lem_10948 d⟩, List.forall_mem_cons.2 ⟨⟨aux_sym_6544, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨aux_sym_1186, aux_sym_5246, by omega, d3⟩⟩⟩⟩) o
  rw [e] at aux_sym_9054
  refine ⟨N, ⟨U, h_step_6638, fun x hx x' hx' => ?_, aux_lem_10846 aux_sym_9054⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.aux_decl_364 (aux_sym_4062 α *ᵥ y + z) ≤ (D.aux_decl_364 y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (aux_lem_32166 h).2.1 m hm m' hm', (aux_sym_6691 m m' t ht t' ht').symm⟩,
    aux_lem_33201.2 fun φ => aux_sym_4184 φ y ▸ Submodule.add_mem_sup ⟨_, aux_lem_33201.1 (aux_lem_32166 h).2.2 φ, rfl⟩ (aux_sym_4812 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (aux_lem_24617 x hx.1 x' hx'.1) ((sInf_le (h_step_42480 y h).2 : D.aux_decl_364 y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine aux_sym_122.aux_sym_5360 (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩ trivial fun v _ => ?_
  rw [trace_eq_lem_82]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 w, neg_eq_zero]
  refine aux_iff_lem_1823.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [aux_sym_1028, aux_eq_lem_10312 w, mulVec_neg, aux_sym_1028, f, cm _ t ht, neg_zero, mulVec_zero]

end aux_sym_6671.Top.AuxNs6326
