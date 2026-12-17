import Proofs.Matrix.MatrixDetLinearMap21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6279
open Matrix aux_sym_6671.L
variable {D D' E : AuxStruct54} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {U : aux_sym_5898 D.n} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {G : aux_sym_5898 E.n}

theorem eq_of_linear_map_lem_25 (φ : ℝ →ₗ[ℚ] ℚ) (a : aux_sym_3583 D.n ℝ) (b : aux_sym_3583 D'.n ℝ) : φ ∘ aux_sym_5035 e a b = aux_sym_5035 e (φ ∘ a) (φ ∘ b) := aux_eq_lem_10637 a b φ
theorem of_linear_map_lem_17 {n : ℕ} {a b : aux_sym_3583 n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub]; exact sub_eq_zero.2 (congrFun (h φ) i))
variable (e α) in
def aux_sym_9866 : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_3583 E.n ℚ := (linearMapDef_122 ℚ e).comp (LinearMap.id.prod α.mulVecLin)
theorem aux_lem_12392 (g : AuxStruct114 e U α G) {a : aux_sym_3583 D.n ℚ} {b : aux_sym_3583 D'.n ℚ} : aux_sym_5035 e a b ∈ G ↔ a ∈ U ∧ b = α *ᵥ a :=
  (g _).trans ⟨fun ⟨x, c, q⟩ => by
    obtain ⟨rfl, rfl⟩ := (aux_iff_lem_1301 a x b (α *ᵥ x)).1 q
    exact ⟨c, rfl⟩, fun ⟨c, q⟩ => ⟨a, c, by rw [q]; rfl⟩⟩
theorem aux_iff_lem_2016 (g : AuxStruct114 e U α G) {a : aux_sym_3583 D.n ℝ} {b : aux_sym_3583 D'.n ℝ} : aux_sym_5035 e a b ∈ aux_sym_4713 G ↔ a ∈ aux_sym_4713 U ∧ b = aux_sym_4062 α *ᵥ a := by
  simp only [L.aux_lem_33201, eq_of_linear_map_lem_25, aux_lem_12392 g, forall_and, ← eq_of_matrix_linear_map_lem_13]
  exact and_congr_right fun _ => ⟨of_linear_map_lem_17, fun q _ => by rw [q]⟩
theorem aux_iff_lem_599 (h : auxDef_688 e) {y a : aux_sym_3583 D.n ℝ} {y₁ b : aux_sym_3583 D'.n ℝ} : aux_sym_5035 e a b ∈ E.pp (aux_sym_5035 e y y₁) ↔ a ∈ D.pp y ∧ b ∈ D'.pp y₁ := by
  constructor
  · rintro ⟨z, q⟩
    obtain ⟨u, v, rfl⟩ := aux_sym_1815 e z
    rw [mulVecLin_apply, aux_eq_lem_15649 h, aux_iff_lem_1301] at q
    exact ⟨⟨u, q.1⟩, v, q.2⟩
  · rintro ⟨⟨u, rfl⟩, v, rfl⟩
    exact ⟨aux_sym_5035 e u v, aux_eq_lem_15649 h _ _ _ _⟩
theorem aux_iff_lem_409 (h : auxDef_688 e) (g : AuxStruct114 e U α G) {y : aux_sym_3583 D.n ℝ} {y₁ : aux_sym_3583 D'.n ℝ} : E.aux_sym_5787 G (aux_sym_5035 e y y₁) ↔ D.aux_sym_5787 U y ∧ y₁ ∈ D'.X ∧
    ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
      ad D'.L ℝ y₁ *ᵥ aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ aux_sym_8218 x) := by
  constructor
  · rintro ⟨a, b, c⟩
    have b' := fun x (u : x ∈ U) x' (u' : x' ∈ U) =>
      (aux_lem_12392 g).1 (aux_eq_lem_15649 h x x' _ _ ▸ b _ ((aux_lem_12392 g).2 ⟨u, rfl⟩) _ ((aux_lem_12392 g).2 ⟨u', rfl⟩))
    have c' : ∀ x ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U ∧ ad D'.L ℝ y₁ *ᵥ aux_sym_8218 (α *ᵥ x) = aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ aux_sym_8218 x) := fun x u => by
      have := c _ ((aux_lem_12392 g).2 ⟨u, rfl⟩)
      rwa [aux_eq_lem_13913, aux_eq_lem_15649 h, aux_iff_lem_2016 g] at this
    exact ⟨⟨((aux_iff_lem_1557 h _ _).1 a).1, fun x u x' u' => (b' x u x' u').1, fun x u => (c' x u).1⟩, ((aux_iff_lem_1557 h _ _).1 a).2,
      fun x u => ⟨fun x' u' => (b' x u x' u').2.symm, (c' x u).2⟩⟩
  · rintro ⟨a, b, c⟩
    refine ⟨(aux_iff_lem_1557 h _ _).2 ⟨a.1, b⟩, fun z u z' u' => ?_, fun z u => ?_⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      obtain ⟨x', v', rfl⟩ := (g z').1 u'
      rw [aux_lem_780, aux_lem_780, aux_eq_lem_15649 h, aux_lem_12392 g]
      exact ⟨a.2.1 x v x' v', ((c x v).1 x' v').symm⟩
    · obtain ⟨x, v, rfl⟩ := (g z).1 u
      rw [aux_lem_780, aux_eq_lem_13913, aux_eq_lem_15649 h, aux_iff_lem_2016 g]
      exact ⟨a.2.2 x v, (c x v).2⟩

theorem aux_sym_2096 : auxDef_9101 := by
  intro D D' E e h
  have aux_sym_8744 : ∀ U α, AuxStruct114 e U α (U.map (aux_sym_9866 e α)) := fun U α z => ⟨fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩, fun ⟨x, a, q⟩ => ⟨x, a, q.symm⟩⟩
  let p : aux_sym_3583 E.n ℚ →ₗ[ℚ] aux_sym_3583 D.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inl i)
  let p' : aux_sym_3583 E.n ℚ →ₗ[ℚ] aux_sym_3583 D'.n ℚ := LinearMap.funLeft ℚ ℚ fun i => e (.inr i)
  have hp : ∀ a b, p (aux_sym_5035 e a b) = a := aux_eq_lem_4363
  have hp' : ∀ a b, p' (aux_sym_5035 e a b) = b := aux_eq_lem_14707
  refine ⟨fun U α => ⟨_, aux_sym_8744 U α⟩, fun G z => ?_, fun U α G g => ⟨?_, fun _ _ => aux_iff_lem_2016 g, fun y y₁ => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (p.comp G.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ⟨w, a⟩ q => by
      obtain ⟨u, v, rfl⟩ := aux_sym_1815 e w
      obtain rfl : u = 0 := (hp u v).symm.trans q
      obtain rfl : v = 0 := z v a
      exact Subtype.ext aux_eq_zero_lem_1992)
    have k : ∀ u v, aux_sym_5035 e u v ∈ G → LinearMap.toMatrix' (p'.comp (G.subtype.comp s)) *ᵥ u = v := fun u v a => by
      have := congrArg (fun w : G => p' w.1) (LinearMap.congr_fun hs ⟨_, a⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, hp', LinearMap.id_apply] at this
      rw [← toLin'_apply, toLin'_toMatrix']
      exact this
    refine ⟨G.map p, LinearMap.toMatrix' (p'.comp (G.subtype.comp s)), fun w => ⟨fun a => ?_, ?_⟩⟩
    · obtain ⟨u, v, rfl⟩ := aux_sym_1815 e w
      exact ⟨u, ⟨_, a, hp u v⟩, by rw [k u v a]; rfl⟩
    · rintro ⟨_, ⟨w', a, rfl⟩, rfl⟩
      obtain ⟨u, v, rfl⟩ := aux_sym_1815 e w'
      rwa [hp, k u v a]
  · obtain rfl : G = U.map (aux_sym_9866 e α) := Submodule.ext fun z => (g z).trans (aux_sym_8744 U α z).symm
    exact (Submodule.equivMapOfInjective _ (fun a b q => ((aux_iff_lem_1301 _ _ _ _).1 q).1) U).finrank_eq.symm
  rw [aux_lem_780]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨a, b⟩ := (aux_iff_lem_409 h g).1 t.1
    refine ⟨⟨a, fun V s l x u => ?_⟩, b⟩
    refine hp x (α *ᵥ x) ▸ t.2 (V.comap p) (fun z c z' c' => ?_) (fun z c => ?_) ((aux_lem_12392 g).2 ⟨u, rfl⟩)
    · obtain ⟨v, w, rfl⟩ := aux_sym_1815 e z
      obtain ⟨v', w', rfl⟩ := aux_sym_1815 e z'
      rw [Submodule.mem_comap, hp] at c c'
      rw [aux_eq_lem_15649 h, Submodule.mem_comap, hp]
      exact s v c v' c'
    · obtain ⟨v, w, rfl⟩ := aux_sym_1815 e z
      refine L.aux_lem_33201.2 fun φ => ?_
      rw [eq_of_linear_map_lem_25, Submodule.mem_comap, hp]
      exact L.aux_lem_33201.1 (l ⟨((aux_iff_lem_2016 g).1 c.1).1, ((aux_iff_lem_599 h).1 c.2).1⟩) φ
  · have aux_sym_10648 := (aux_iff_lem_409 h g).2 ⟨t.1.1, t.2⟩
    refine ⟨aux_sym_10648, fun V s l z u => ?_⟩
    obtain ⟨x, v, rfl⟩ := (g z).1 u
    refine (t.1.2 (U ⊓ V.comap (aux_sym_9866 e α)) (fun a c a' c' => ⟨t.1.1.2.1 a c.1 a' c'.1, ?_⟩) (fun a c => ?_) v).2
    · have := s _ c.2 _ c'.2
      change ad E.L ℚ (aux_sym_5035 e a (α *ᵥ a)) *ᵥ aux_sym_5035 e a' (α *ᵥ a') ∈ V at this
      rwa [aux_eq_lem_15649 h, ← (t.2.2 a c.1).1 a' c'.1] at this
    · have k : ∀ b ∈ aux_sym_4713 U, ad D'.L ℝ y₁ *ᵥ (aux_sym_4062 α *ᵥ b) = aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ b) := fun b d => by
        have := aux_sym_122.aux_mem_lem_2277 aux_sym_10648 ((aux_iff_lem_2016 g).2 ⟨d, rfl⟩)
        rw [aux_eq_lem_15649 h, aux_iff_lem_2016 g] at this
        exact this.2
      have m : aux_sym_5035 e a (aux_sym_4062 α *ᵥ a) ∈ aux_sym_4713 V := l ⟨(aux_iff_lem_2016 g).2 ⟨c.1, rfl⟩, (aux_iff_lem_599 h).2 ⟨c.2, -(aux_sym_4062 α *ᵥ (ad D.L ℝ y *ᵥ a)), by
        rw [mulVecLin_apply, mulVec_neg, k _ (aux_sym_122.aux_mem_lem_2277 t.1.1 c.1), aux_eq_lem_12914 t.1.1.1 c.2, mulVec_neg, neg_neg]⟩⟩
      refine L.aux_lem_33201.2 fun φ => ⟨L.aux_lem_33201.1 c.1 φ, ?_⟩
      have := L.aux_lem_33201.1 m φ
      rwa [eq_of_linear_map_lem_25, eq_of_matrix_linear_map_lem_13] at this

end aux_sym_6671.aux_sym_2902.aux_sym_6279
