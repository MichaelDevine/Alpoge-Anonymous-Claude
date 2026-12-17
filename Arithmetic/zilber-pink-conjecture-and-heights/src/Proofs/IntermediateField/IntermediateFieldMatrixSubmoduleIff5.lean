import Proofs.Matrix.MatrixComplexCard
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.Matrix.MatrixSubmoduleLinearMapEq58

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.IntermediateFieldMatrixNs2
open aux_sym_6671 Matrix AuxNs924 K K.P aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.aux_sym_3000.MatrixSubmoduleNs17 aux_sym_6671.AuxNs6498.AuxNs6648 Submodule
open aux_sym_6671.Lie (AuxNs2409 aux_sym_1028)
open aux_sym_6671.Top (aux_sym_6424)
variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {F G : Sc} {R n r j : ℕ} {L : MatrixSumStruct n} {E E₀ : aux_sym_6424}

theorem aux_decl_458 (c : D.aux_sym_5619 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.aux_iff_lem_1823.trans (forall₂_congr fun b _ => by rw [aux_eq_lem_10312, neg_eq_zero]))
theorem aux_lem_19482 : submoduleComplexDef_29 := fun D 𝔱 y h c => by
  classical
  have a := aux_decl_458 c
  obtain ⟨I, _, β, χ, e, s⟩ := aux_sym_9191 h a
  refine ⟨fun x => ⟨fun k => aux_mem_lem_2449 a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (aux_eq_zero_lem_615 a (aux_sym_8779.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => aux_lem_40 β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, aux_sym_8779.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, aux_sym_8779.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (aux_sym_3752 (t := aux_sym_8218 t) (connectedComponentIn_subset _ _ h.1)
    (aux_injective_lem_170 ((aux_eq_lem_7569 _ _).trans ((aux_eq_zero_lem_615 a (aux_lem_1289.2 h.2.2) (aux_sym_8779.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ aux_sym_13 𝔱 := by
    by_contra! k
    exact m (aux_lem_40 β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (aux_sym_135 (aux_sym_8218 t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (aux_lem_40 β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : aux_sym_13 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact aux_lem_4604 (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, aux_sym_8779.2 d⟩ j).trans (((aux_sym_2649 β (e ⟨_, aux_sym_8779.2 d⟩) (w u d) p).trans
        (aux_sym_2649 β (e ⟨_, aux_sym_8779.2 d⟩) (b u d) o).symm).trans (f ⟨_, aux_sym_8779.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : aux_sym_3583 n ℂ}
theorem up {i : ℕ} (h : aux_sym_1701 (s.aux_sym_326 i) x) (l : i ≤ j := by omega) : aux_sym_1701 (s.aux_sym_326 j) x := aux_sym_8505 h (s.up l)
theorem aux_sym_255 (h : aux_sym_1701 (s.aux_sym_326 j) x) (h' : aux_sym_1701 (s.aux_sym_326 j) y) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (x * y) := aux_sym_8505 (aux_lem_24486 h h' (aux_sym_105 (s.aux_sym_8675 j))) (s.aux_sym_212 j 4)
theorem aux_sym_68 (h : aux_sym_1701 (s.aux_sym_326 j) x) (h' : aux_sym_1701 (s.aux_sym_326 j) y) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (x + y) := aux_sym_8505 (aux_lem_16060 h h' (aux_sym_105 (s.aux_sym_8675 j))) (s.aux_sym_212 j 4)
variable (c : aux_sym_270 L (s.aux_sym_326 0))
include c
theorem aux_decl_179 (h : aux_sym_8288 (s.aux_sym_326 j) v) (h' : aux_sym_8288 (s.aux_sym_326 j) w) : aux_sym_1701 (s.aux_sym_326 (j + 2)) (∑ k, v k * w k) :=
  aux_sym_8505 (sum_mem_of_card_lem_2 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => aux_sym_255 (h k) (h' k)) (s.aux_sym_212 _ 4)
theorem aux_sym_6198 (h : aux_sym_8288 (s.aux_sym_326 j) v) : aux_sym_10453 (s.aux_sym_326 (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact aux_decl_179 c h fun k => up (aux_lem_17504 (c.2 k p q) (aux_sym_105 (s.aux_sym_8675 0)))
theorem aux_sym_1795 (h : aux_sym_8288 (s.aux_sym_326 j) v) (h' : aux_sym_8288 (s.aux_sym_326 j) w) : aux_sym_8288 (s.aux_sym_326 (j + 4)) (B L v w) := fun p => aux_decl_179 c (aux_sym_6198 c h p) fun k => up (h' k)
end
theorem fin (h : aux_sym_10637 F G) (b : aux_sym_6058 R) (j : ℕ) (l : j ≤ 99 := by omega) : (aux_sym_6872 h.1 b).aux_sym_326 j ≤ G R := ((aux_sym_6872 h.1 b).up l).trans (h.2 R)

theorem aux_lem_29735 (h : aux_sym_10637 F G) (lin : aux_sym_556 F) (aux_sym_6015 : auxDef_2013 F) : complexDef_502 G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := aux_sym_6872 h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.aux_sym_326 j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, aux_sym_8288 R t → aux_sym_10453 (s.aux_sym_326 2) (ad D.L ℂ (aux_sym_135 (aux_sym_8218 t))) := fun t v => aux_sym_6198 (s := s) (j := 0) c fun k => aux_sym_2284 (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, aux_sym_8288 R t → aux_sym_1701 (s.aux_sym_326 3) (l t) := fun t o v => (s.aux_decl_289 2).symm ▸ (aux_sym_6015 _ _ (s.aux_sym_8675 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => aux_sym_8505 (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ aux_sym_8288 R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (aux_sym_135 (aux_sym_8218 i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, aux_sym_8288 R t → ad D.L ℂ (aux_sym_135 (aux_sym_8218 t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ aux_sym_8288 (F (s.aux_sym_326 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.aux_sym_8675 5) (cd 5) (fun i k => aux_sym_68 (up (q _ i.1.2.2 _ _)) (aux_sym_255 (p _ i.1.2.1 i.1.2.2)
      (aux_lem_17504 (by split_ifs <;> simp [aux_sym_105 (s.aux_sym_8675 3) (k := 1)]) (aux_sym_105 (s.aux_sym_8675 3))))) fun _ => aux_sym_738 (aux_sym_105 (s.aux_sym_8675 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (complex_mem_lem_72 (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | aux_sym_8288 R x}, ∃ c : ℂ, B D.L (aux_sym_5937 _ t) x = c • x ∧ B D.L (aux_sym_5937 _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, aux_eq_lem_16066 t ▸ (w t o.1).1, aux_eq_lem_16066 t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (aux_sym_5937 _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((aux_lem_19482 D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [aux_eq_lem_16066] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => aux_sym_8505 (v2 i) ((s.aux_decl_289 5).ge.trans (fin h b 6)), v3⟩

theorem aux_sym_226 {J U} {A : aux_sym_3535 r} (P : AuxNs2409 L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : AuxNs2409 L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, aux_sym_1028 L ℂ (c • x) (d • y) = (c * d) • aux_sym_1028 L ℂ x y := fun c d x y => by
    rw [aux_sym_1028, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, aux_sym_1028]
  have h : ∀ i, aux_sym_1028 L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = aux_sym_1028 L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.aux_sym_1814, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, aux_sym_1028, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [aux_eq_lem_16489, aux_sym_1028, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.aux_sym_4448 σ i)
  · rw [h, h, P.tor]
  · simpa only [aux_eq_lem_16489, fun (W : Submodule ℂ (aux_sym_3583 n ℂ)) (σ : aux_sym_5908) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [aux_eq_lem_16489, b]
    exact W.smul_mem _ (P.aux_sym_407 W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : aux_sym_10637 F G) (aux_sym_1168 : complexDef_502 F) : auxDef_380 G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := aux_sym_6872 h.1 c.1
  have t := aux_sym_9805 P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (aux_sym_1701 (G R) ((d • P.e i) k) ∧ aux_sym_1701 (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 aux_sym_1247 using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := aux_lem_19482 D 𝔱 J a z
    have aux_sym_2187 : ∀ a ∈ 𝔱, B D.L (aux_sym_135 (aux_sym_8218 a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S aux_sym_4629) (aux_sym_1247 a m)
      rw [← complex_eq_lem_416, aux_eq_lem_8101, aux_eq_lem_7416, eq_of_complex_lem_864, t.aux_sym_3644, map_smul, aux_lem_18036, (r2 l _ aux_sym_1247 (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.aux_sym_65 i) this
    have e0 : P.e i ∉ aux_sym_13 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.aux_decl_116 i).symm.trans (aux_eq_zero_lem_615 (aux_decl_458 z) ((r1 _).1 fun a m => by
      rw [← complex_eq_lem_416, aux_sym_7980, aux_sym_2187 a m, complex_eq_lem_416 (aux_sym_135 _), aux_sym_1247 a m]; simp) m))
    have aux_sym_1305 : P.f i ∉ aux_sym_13 𝔱 := fun m => e0 (by rw [← aux_eq_lem_9623 (P.e i), t.aux_sym_3644]; exact aux_mem_lem_754 aux_sym_4629 _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := aux_sym_1168 D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨aux_sym_1247 a m, l1 a m⟩
    obtain ⟨-, d', h_step_42966, h_step_15848, h_step_21240⟩ := aux_sym_1168 D R 𝔱 J (-l) _ E₀ c a z u aux_sym_1305 fun a m => ⟨aux_sym_2187 a m, neg_mem (l1 a m)⟩
    replace d1 : aux_sym_8288 (s.aux_sym_326 1) (d • P.e i) := d1
    replace h_step_15848 : aux_sym_8288 (s.aux_sym_326 1) (d' • P.f i) := h_step_15848
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.aux_decl_116, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨aux_sym_8505 (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact aux_sym_8505 (aux_sym_255 (aux_sym_255 (up (aux_sym_68 (d1 j) (d1 j))) (aux_lem_4805 (aux_sym_1795 c.2 (aux_sym_1795 c.2 d1 h_step_15848) (fun k => up (d1 k)) j))) (up (h_step_15848 k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (AuxStruct101.aux_sym_1028 (AuxStruct101.aux_sym_1028 d2 h_step_21240) d2 j))) (h_step_21240 k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := aux_sym_226 P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, aux_sym_8505 a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end aux_sym_4729.aux_sym_5021.IntermediateFieldMatrixNs2
