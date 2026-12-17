import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.Matrix.MatrixDetRingHom34
import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.Matrix.MatrixFinrankSubmodule25

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.E
open Matrix aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.aux_sym_2902 aux_sym_6671.Z.AuxNs34
open aux_sym_6671.L (aux_eq_lem_4990 aux_eq_lem_9070 aux_eq_lem_10532)

theorem aux_decl_209 {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : AuxStruct54} {q N : ℕ} {α β α' β' : aux_sym_5046 D.n ℚ} {w w' s s' v A B : aux_sym_5046 D.n ℤ} {δ : aux_sym_5527 D.n}
abbrev aux_sym_5985 (n q : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def AuxStruct77 (s : aux_sym_5046 D.n ℤ) : Prop := aux_sym_2711 3 s 1 ∧ IsUnit (aux_sym_5985 _ q s)
variable (q) in
def aux_sym_4500 (w : aux_sym_5046 D.n ℤ) (α β : aux_sym_5046 D.n ℚ) : Prop := ∃ s, AuxStruct77 q s ∧ β * aux_sym_7081 _ w = aux_sym_7081 _ s * α
theorem AuxStruct77.mul (h : AuxStruct77 q s) (h' : AuxStruct77 q s') : AuxStruct77 q (s * s') :=
  ⟨by simpa only [mul_one] using aux_sym_6724 h.1 h'.1, map_mul (aux_sym_5985 _ q) s s' ▸ h.2.mul h'.2⟩
theorem aux_lem_30437 (h : δ ∈ D.aux_sym_5807 3) : AuxStruct77 q δ.1 := ⟨aux_sym_8451 h, δ.isUnit.map _⟩
theorem aux_sym_1175 (h : IsUnit (aux_sym_5985 _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem aux_sym_4500.aux_sym_62 : aux_sym_4500 q 1 α α := ⟨_, aux_lem_30437 (one_mem _), by simp⟩
theorem aux_sym_4500.mul (h : aux_sym_4500 q w' β β') (h' : aux_sym_4500 q w α β) : aux_sym_4500 q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem aux_sym_4500.left (h : aux_sym_4500 q w α β) (a : δ ∈ D.aux_sym_5807 3) : aux_sym_4500 q w α (aux_sym_5088 δ * β) :=
  one_mul w ▸ aux_sym_4500.mul ⟨_, aux_lem_30437 a, by rw [map_one, mul_one]; rfl⟩ h
theorem aux_sym_1850 (h : aux_sym_4596 D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (det_lem_54 h.1.1)

theorem aux_sym_1626 (h : aux_sym_4596 D q α) (h' : aux_sym_4596 D q β) (a : AuxStruct77 q s) (b : AuxStruct77 q s')
    (e : β * α⁻¹ * aux_sym_7081 _ s = aux_sym_7081 _ s' ∨ aux_sym_7081 _ s * (β * α⁻¹) = aux_sym_7081 _ s') : ∃ δ ∈ D.aux_sym_5807 3, β = aux_sym_5088 δ * α := by
  obtain ⟨x, y, k⟩ := (aux_sym_1175 a.2).mul_right (aux_sym_1175 a.2)
  have i := mul_mem (aux_mem_lem_2426 h'.1.2) (aux_mem_lem_2426 h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ aux_sym_10380 _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (aux_sym_7081 _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := aux_lem_29948 (aux_lem_30736 (A := d) (e.elim (fun e => aux_lem_11936 e ▸ by
    simpa only [mul_one] using aux_sym_6724 (aux_sym_6933 (A := d)) (aux_lem_4726 a.1)) fun e => aux_lem_11936 e ▸ by
      simpa only [one_mul] using aux_sym_6724 (aux_lem_4726 a.1) (aux_sym_6933 (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := aux_lem_24660 (aux_lem_28435 h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, aux_sym_1850 h, mul_one]⟩
theorem aux_sym_4500.aux_decl_90 (r : aux_sym_4500 q w α β) (r' : aux_sym_4500 q w α' β) (h : aux_sym_4596 D q α) (h' : aux_sym_4596 D q α') : ∃ δ ∈ D.aux_sym_5807 3, α' = aux_sym_5088 δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  aux_sym_1626 h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (aux_sym_1850 h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : aux_sym_4596 D q α) (a : aux_sym_7081 _ A = q • α) (b : aux_sym_7081 _ B = q • β) (g : AuxStruct77 q v) (c : aux_sym_2711 (3 * q ^ 3) (B * w) (v * A)) :
    aux_sym_4500 q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := aux_lem_22820.1 c
  obtain ⟨A', a'⟩ := aux_mem_lem_2426 h.2.1.2
  have k : aux_sym_2711 (3 * q) (v + (3 * q) • (t * A')) v := aux_lem_22820.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨aux_lem_30736 (aux_sym_9260 (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (aux_lem_1067.1 (aux_sym_9260 (dvd_mul_left q 3) k))).mpr g.2⟩,
    aux_eq_lem_12967 q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (aux_sym_7081 _ t), aux_sym_1850 h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : aux_sym_4500 q w α β) (r' : aux_sym_4500 q w' α β') (c : aux_sym_2711 (3 * q ^ 3) w w') (k : aux_sym_4596 D q α) (h : aux_sym_4596 D q β) (h' : aux_sym_4596 D q β') :
    ∃ δ ∈ D.aux_sym_5807 3, β' = aux_sym_5088 δ * β := by
  obtain ⟨A, a⟩ := aux_mem_lem_2426 k.1.2
  obtain ⟨B, b⟩ := aux_mem_lem_2426 h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : aux_sym_7081 _ (B * w') = aux_sym_7081 _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (aux_lem_11936 E ▸ aux_sym_6724 (aux_sym_6933 (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine aux_sym_1626 h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (det_lem_54 k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, aux_sym_1850 h, one_mul]
theorem aux_lem_451 {ι : Type} (f : ι → aux_sym_5046 D.n ℤ) (h : ∀ a b, aux_sym_2711 (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => aux_sym_5985 _ (3 * q ^ 3) (f a) := fun a b e => h a b (aux_lem_1067.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [aux_sym_5046, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem aux_lem_184 {𝒜 : Set (aux_sym_5046 D.n ℚ)} (h : ∀ α ∈ 𝒜, aux_sym_4596 D q α) : ∃ (k : ℕ) (a : Fin k → aux_sym_5046 D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.aux_sym_5807 3, a ω' = aux_sym_5088 δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.aux_sym_5807 3, a ω = aux_sym_5088 δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => aux_sym_4500 q 1 α.1 β.1, fun _ => .aux_sym_62, fun {α β} r =>
    let ⟨_, a, e⟩ := aux_sym_4500.aux_decl_90 .aux_sym_62 r (h _ β.2) (h _ α.2); e ▸ aux_sym_4500.aux_sym_62.left a, fun r r' => one_mul (1 : aux_sym_5046 D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => aux_mem_lem_2426 (h _ α.2).1.2
  obtain ⟨f, l⟩ := aux_lem_451 q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (aux_lem_30437 (one_mem _)) (by simpa using aux_lem_4726 c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (aux_sym_4500 q 1 _) k).mpr (aux_sym_4500.aux_sym_62.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, aux_sym_4500.aux_decl_90 .aux_sym_62 (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem aux_lem_173 (aux_sym_9828 : auxDef_11408) (c2 : F.aux_sym_2246) : auxDef_12415 := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, aux_sym_6438⟩ := aux_lem_184 q0 (𝒜 := {α | aux_sym_4596 D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, aux_sym_8753⟩, -⟩ := aux_sym_9828 D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.aux_sym_179 U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (aux_sym_8753 y h).2.1 (aux_sym_8753 _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨aux_lem_28435 h.1.1 (aux_lem_10051 g), aux_lem_13046 q0 ?_⟩, ⟨aux_lem_29732 (aux_lem_28435 h.1.1 (aux_lem_10051 g)),
      aux_lem_13046 q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := aux_sym_6438 α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, aux_sym_5088, aux_sym_5088, (aux_eq_lem_10532 δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (aux_mem_lem_2426 h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := aux_sym_5088 γ) (aux_eq_lem_10532 γ).1]
    exact mul_mem ⟨_, rfl⟩ (aux_mem_lem_2426 h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (aux_sym_8753 _ m).1 (e.symm ▸ (aux_sym_4503.aux_decl_416 g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem aux_sym_8784 : auxDef_7493 := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (aux_lem_419 D (auxDef_13783 C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (aux_lem_419 D (auxDef_13783 C) σ y y' v m').1
  rw [aux_iff_lem_888 w.c w'.c] at l
  have z : ∀ {u v' : ℕ → aux_sym_5046 D.n ℤ} {α β}, AuxNs6696 u → AuxNs6696 v' → aux_sym_41 u * aux_sym_7848 α * aux_sym_41 v' = aux_sym_7848 β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := aux_mem_lem_2426 d
    exact aux_lem_13046 q0 ((aux_eq_lem_8362 ((c.mul (.const A)).mul c') (by
      rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, show aux_sym_3395 A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.AuxNs1714 σ x x' u → ∀ a, (∀ x ∈ D.X, aux_sym_8701 D x a) → aux_sym_41 u *ᵥ aux_sym_4055 a = aux_sym_4055 a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := aux_lt_lem_566 a a
    (aux_iff_lem_1864 (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show aux_sym_8218 ((d : ℚ) • a) = (d : ℝ) • aux_sym_8218 a from funext fun i => by simp [aux_sym_8218], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨aux_lem_29732 i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => aux_lem_30062 ?_⟩
  · rw [← one_mul (aux_sym_41 u), ← aux_eq_lem_885, ← nonsing_inv_mul _ (det_lem_54 i), aux_eq_lem_11842, mul_assoc (aux_sym_7848 β⁻¹), ← l, mul_assoc (aux_sym_7848 β⁻¹),
      mul_assoc (aux_sym_41 v), ← aux_eq_lem_11842, mul_eq_one_comm.1 (aux_sym_1850 h), aux_eq_lem_885, mul_one, mul_assoc, w'.i, mul_one]
  rw [← aux_sym_587, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, aux_sym_587, h.2.2 a k, f m' a k, f m a k]

theorem aux_sym_5829 : auxDef_13169 := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.aux_sym_3308
  obtain ⟨k, a, a1, a2, a3, aux_sym_6438⟩ := aux_lem_184 q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have aux_sym_3759 : 0 < 3 * q ^ 3 := by positivity
  have h_step_15625 : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (aux_sym_5046 D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | AuxStruct77 q p.1 ∧ (∀ z, aux_sym_2711 q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, aux_sym_8701 D x (aux_sym_7755 z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, aux_sym_4500 q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨aux_lem_30437 (one_mem _), fun z => ⟨by simpa using aux_sym_6933, fun _ i => by simp⟩, fun _ => .aux_sym_62⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := aux_sym_6724 (aux_sym_6933 (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using aux_lem_30736 this (aux_sym_6724 (r.2.1 _).1 aux_sym_6933), fun c i => by
        have := dvd_add (aux_sym_4503.aux_lem_22942 p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have aux_sym_1573 : ∀ {σ x x' u}, C.AuxNs1714 σ x x' u → AuxStruct77 q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨aux_lem_30736 (aux_lem_4726 ((C.wf _ _ _ _ m).2.2.2.1 3 _ aux_sym_3759 (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (aux_sym_5985 _ q) _ _).symm.trans ((aux_lem_1067.1 (aux_sym_9260 h_step_15625 (aux_lem_21845 (c _ aux_sym_3759)))).trans (map_one (aux_sym_5985 _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := aux_decl_209 ((MonoidHom.snd _ _).comp M.subtype) (((aux_sym_5985 D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (aux_lem_1067.1 (h.core p.1.1 (aux_sym_1175 p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := aux_sym_6438 α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * aux_sym_7081 _ _ = aux_sym_7081 _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = aux_sym_7081 _ s * (aux_sym_7081 _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show aux_sym_7081 _ δ⁻¹.1 * aux_sym_5088 δ = 1 from (aux_eq_lem_10532 δ).2, one_mul])).trans (map_one (aux_sym_5985 _ l))
  have aux_sym_1952 : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → aux_sym_2711 (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.AuxNs1714 σ x x' u → (∀ ω, ∃ ω', aux_sym_4500 q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = aux_sym_3555 l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).aux_decl_90 (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨aux_sym_1573 m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ aux_sym_3759 z).imp (aux_sym_9260 h_step_15625)
      fun c k i => (Int.natCast_dvd_natCast.2 h_step_15625).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (aux_lem_1067.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ aux_sym_3759 (lq.trans h_step_15625))).symm, e ▸ f2⟩
  choose ι aux_sym_7635 aux_sym_4725 aux_sym_5959 using fun γ : D.aux_sym_5807 3 => mk (fun ω ω' => ∃ δ ∈ D.aux_sym_5807 3, a ω' * aux_sym_5088 γ.1 = aux_sym_5088 δ * a ω)
    ((auxDef_13783 C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := aux_sym_6438 _ (h.aux_sym_8472 _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * aux_sym_5088 γ.1 = aux_sym_5088 δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show aux_sym_5088 γ.1⁻¹ * aux_sym_5088 γ.1 = 1 from (aux_eq_lem_10532 γ.1).2, mul_one]
      exact ⟨ω', ⟨_, aux_lem_30437 c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (aux_sym_1952 (aux_sym_7635 _) (M.mul_mem (aux_sym_7635 γ) (aux_sym_7635 δ)) aux_sym_6933), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (aux_lem_451 q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((aux_sym_1952 (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, aux_sym_4725, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := aux_sym_5959 γ ω
    have := ((h.aux_sym_8472 _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.aux_sym_8472 _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.aux_sym_7594 σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := aux_sym_6438 β f
  obtain ⟨A, hA⟩ := aux_mem_lem_2426 (d ω).1.2
  obtain ⟨B, hB⟩ := aux_mem_lem_2426 (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (aux_sym_1573 m') (aux_lem_4726 ((aux_iff_lem_1443 c1 c2).2 ?_ _ aux_sym_3759))).left f', fun i z => ?_⟩
  · rw [show aux_sym_3395 A = _ from hA, show aux_sym_3395 B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (aux_iff_lem_888 c1 c2).1 e]
  rw [r, e', ((h.aux_sym_8472 β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end aux_sym_6671.aux_sym_7103.E
