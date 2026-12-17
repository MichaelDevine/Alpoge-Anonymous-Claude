import Proofs.Valuation.ValuationMatrixDet9
import Proofs.PowerSeries.PowerSeriesMatrixIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 MvPolynomial
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over)
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L L' N d : ℕ} {a a' : AuxStruct121 e.w 𝒞 e.s L}
  {b b' : AuxStruct121 e.w 𝒞 e.s L'} {κ κ' : aux_sym_5046 D.n (aux_sym_1633 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : aux_sym_5046 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : aux_sym_5046 D.n ℚ}
theorem aux_eq_lem_13763 (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem aux_lem_15158 (β : A →+* B) (h : AuxNs14 e N a a' κ j x x' Γ) : AuxNs14 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [aux_eq_lem_13763, h f t, map_zero]
theorem aux_sym_1379 (β : A →+* B) (i : Function.Injective β) (h : AuxNs14 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    AuxNs14 e N a a' κ j x x' Γ := fun f t => i (by rw [← aux_eq_lem_13763, h f t, map_zero])
theorem aux_lem_25266 (β : A →+* B) (h : AuxNs5395 e N a a' κ j x x' Γ) : AuxNs5395 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [aux_eq_lem_13763, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem aux_lem_2370 {β : A →+* B} (s : aux_sym_305 p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1112 (P : AuxNs4262 p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem aux_lem_24526 (P : AuxNs4262 p A) (h : AuxNs5395 e N a a' κ j x x' Γ) : AuxNs14 e N a a' κ j x x' Γ := fun f t =>
  aux_eq_zero_lem_1112 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem aux_lem_12445 (h : AuxNs14 e N a a' κ j x x' Γ) : AuxNs6441 e.H e.μ Γ := (aux_iff_lem_1719 e.toAuxStruct242).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (of_complex_lem_915 e.toAuxStruct242 (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem aux_lem_19565 (c : normDef_41 L κ κ') (h : AuxNs5395 e N a a' κ j x x' Γ) : AuxNs5395 e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, aux_sym_2605.2 fun q => (aux_sym_2605.1 u.2.1 q).trans (aux_sym_2605.1 c q), u.2.2⟩
theorem aux_sym_5824 (n : ¬ (p : A) ∣ 1) (h : AuxNs5395 e N a a' κ j x x' Γ) : ∃ α, aux_sym_10430 D D (p ^ (2 * N)) α ∧ normDef_41 L (aux_sym_4055 p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem aux_lem_11859 (l : L' * d ^ 2 ∣ L) (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d α') {u v : aux_sym_5046 D.n (aux_sym_1633 p)} (c : normDef_41 L u v) :
    normDef_41 L' (aux_sym_4055 p α' * u * aux_sym_4055 p α⁻¹) (aux_sym_4055 p α' * v * aux_sym_4055 p α⁻¹) := aux_sym_2605.2 fun q => by
  have := aux_sym_3122 q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((norm_lem_6 h').mul ((aux_sym_2605.1 c q).mono (aux_sym_7175 q l)) (by positivity) (by positivity)).mul (norm_lem_6 (aux_lem_33225 h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ aux_sym_8795 D p 3) (m' : κ' ∈ aux_sym_8795 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (aux_sym_2187 : 3 ∣ L') (h : aux_sym_10430 D D d α)
  (h' : aux_sym_10430 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * aux_sym_4055 p α = aux_sym_4055 p α' * κ)
include h3 m m' c l aux_sym_2187 h h' o o' t
theorem aux_lem_27924 {β y ξ aux_sym_444 Γ} (u : AuxNs2322 e N a a' κ β y ξ aux_sym_444 Γ) :
    AuxNs2322 e N b b' κ' (α' * β * α⁻¹) (aux_sym_79 α y) (ξ.comp η) (aux_sym_444.comp η') (g'.1.map aux_sym_444 * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have aux_sym_2187 := aux_sym_2187.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := aux_eq_lem_2389 h3 aux_sym_2187 o w
  obtain ⟨F', z', s'⟩ := aux_eq_lem_2389 h3 aux_sym_2187 o' w'
  have t1 : aux_sym_4055 p α' * κ * aux_sym_4055 p α⁻¹ = κ' := by rw [← t, mul_assoc, aux_eq_lem_12394 h, mul_one]
  have c1 := aux_lem_11859 l h h' cg
  have c2 := aux_lem_11859 l h' h (aux_sym_2605.2 fun q => aux_lem_10189 (aux_sym_2605.1 cg q) (norm_nonneg _) (aux_eq_lem_12667 k) (aux_eq_lem_4967 h3 m.1)
    ((norm_lem_6 (aux_lem_33225 k)).mono (by rw [Nat.cast_pow, norm_pow, aux_sym_10535 aux_decl_168, one_pow, inv_one])) (aux_iff_lem_890.1 m.2.2 q))
  have t2 : aux_sym_4055 p α * κ⁻¹ * aux_sym_4055 p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, aux_eq_lem_13502 h', inv_eq_left_inv (aux_eq_lem_12394 h), mul_assoc]
  rw [t1, ← aux_eq_lem_7517, ← aux_eq_lem_7517] at c1
  rw [t2, ← aux_eq_lem_7517, ← aux_eq_lem_7517] at c2
  refine ⟨aux_lem_12350 (mul_right_comm d _ d ▸ aux_lem_5129 (aux_lem_5129 h' k) (aux_lem_33225 h)) (c.mul_left c)
    (fun q => (aux_sym_2605.1 c1 q).aux_lem_16179 (aux_sym_10707 q _) (aux_lem_12701 m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (aux_eq_lem_8832 h), ← mul_assoc]
    exact (aux_sym_2605.1 c2 q).aux_lem_16179 (aux_sym_10707 q _) (aux_iff_lem_890.1 m'.2.2 q)
  · rwa [aux_lem_12298, aux_eq_lem_1689 h, aux_lem_12298]
  · refine eq_of_matrix_complex_lem_169 h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), eq_of_ring_hom_lem_79, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← aux_eq_lem_12289, ← aux_eq_lem_12289, mul_assoc _ α⁻¹, aux_eq_lem_14076 h, mul_one]
theorem aux_lem_24945 (u : AuxNs5395 e N a a' κ j x x' Γ) : AuxNs5395 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → AuxNs297 e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : aux_sym_5046 e.s.N (AuxNs297 e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ aux_sym_444 Γ' ⟨d', γ, γ', τ, w, r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, h_step_47472⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, aux_lem_5129 h r2, aux_lem_5129 h' aux_sym_1252, by rw [aux_sym_8663, aux_lem_12298], aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713, ?_⟩
    (aux_lem_27924 h3 m m' c l aux_sym_2187 h h' o o' t v)).trans (k _ e.ι ξ aux_sym_444 Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, aux_eq_lem_14076 h, one_mul, mul_assoc, h_step_47472, mul_assoc]
omit h3 m m' c l aux_sym_2187 h h' o o' t
theorem aux_sym_5146 : ringHomCoprimeDef_3 := aux_sym_4472.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨aux_lem_15158 β, aux_sym_1379 β, fun s r h i f t =>
  aux_lem_2370 s r i _ (aux_eq_lem_13763 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => aux_lem_25266 β h, fun P => ⟨aux_lem_24526 P h, aux_lem_12445 (aux_lem_24526 P h)⟩,
    fun _ c => aux_lem_19565 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l aux_sym_2187 m k k' o o' t => aux_lem_24945 h3 m m' c l aux_sym_2187 k k' o o' t h⟩⟩

end aux_sym_6671.aux_sym_4504.X
