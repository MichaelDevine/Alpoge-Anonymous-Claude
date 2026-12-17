import Proofs.MvPolynomial.MvpolyMatrixIdeal34
import Proofs.Matrix.MatrixLinearMapLocalRing

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3383
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 IsLocalRing
open Ideal (mem_span_singleton)
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)

theorem aux_lem_4731 : auxDef_4276 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], AuxNs4262 p A → aux_sym_5566.AuxStruct77 H A := fun _ _ H s =>
  ⟨(aux_sym_9261 H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.aux_sym_1573 le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (aux_lem_11361 P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : aux_sym_5046 n W}
theorem aux_lem_4235 (h : g ∈ aux_sym_7044 H μ σ) (h' : g' ∈ aux_sym_7044 H μ σ) : g * g' ∈ aux_sym_7044 H μ σ := ⟨mul_mem h.1 h'.1, by rw [Matrix.map_mul, h.2, h'.2]⟩
theorem aux_lem_2273 (h : ringHomSubringDef H g) (h' : ringHomSubringDef H g') : ringHomSubringDef H (g * g') :=
  ⟨(aux_lem_31527 (aux_decl_274 h.1) (aux_decl_274 h'.1)).1, fun F _ f => by rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem aux_lem_10691 (h : ringHomSubringDef H g) (z : W →+* A) : ringHomSubringDef H (g.map z) := ⟨(of_ring_hom_lem_48 (aux_decl_274 h.1) z).1, fun F _ f => h.2 F (f.comp z)⟩
variable (γ : aux_sym_5566.AuxStruct77 H W) (h : g ∈ aux_sym_7044 H μ σ)
include γ h
theorem aux_lem_8359 : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) g := ⟨γ.aux_lem_22736 h.1, fun i j => not_imp_comm.1 ((γ.aux_le_lem_5300 h.1).2 i j)⟩
theorem aux_mem_lem_2149 : g⁻¹ ∈ aux_sym_7044 H μ σ := let ⟨_, a, e, _⟩ := γ.aux_lem_3476 h.1
  ⟨inv_eq_right_inv e ▸ a, by rw [aux_lem_25977 (det_lem_27 (aux_lem_8359 γ h)), h.2]⟩
theorem aux_lem_8753 : ringHomSubringDef H g := ⟨γ.aux_lem_22736 h.1, fun _ _ f => aux_sym_5566.aux_sym_6413 f γ.two (aux_sym_5566.aux_lem_12449 le_top h.1)⟩
end

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D 𝒞 p)
def aux_sym_6738 {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (_ : primeDef_117 Q) : Prop := ∃ c, Q e c
structure aux_sym_10496 : Prop where
  aux_sym_7314 : auxDef_6781
  aux_sym_4847 : auxDef_12116
  aux_sym_5086 : aux_sym_7947
  el : aux_sym_8539
  eps : ringHomSumDef
  aux_sym_2674 : ringHomDef_31
  aux_sym_5134 : ringHomDef_172
  nb : aux_sym_4453
  span : auxDef_5261
structure AuxStruct224 (𝔥 : aux_sym_10496) : Prop where
  h3 : 3 < p
  aux_sym_1573 : aux_sym_5566.AuxStruct77 e.H e.W
  fb : aux_sym_6738 e (toE (toP aux_sym_6671.aux_sym_6522.aux_sym_304))
  aux_sym_2674 : aux_sym_6738 e 𝔥.aux_sym_2674
  aux_sym_5134 : aux_sym_6738 e (toE (toP 𝔥.aux_sym_5134))
  nb : aux_sym_6738 e 𝔥.nb
  span : aux_sym_6738 e 𝔥.span
theorem aux_decl_203 (𝔥 : aux_sym_10496) : primeDef_117 fun e _ => AuxStruct224 e 𝔥 :=
  aux_lem_24481 (toE (toP aux_lem_4731)) <| aux_lem_24481 (toE (toP aux_sym_6671.aux_sym_6522.aux_sym_304)) <| aux_lem_24481 𝔥.aux_sym_2674 <| aux_lem_24481 (toE (toP 𝔥.aux_sym_5134)) <| aux_lem_24481 𝔥.nb <| aux_lem_24481 𝔥.span <|
    aux_decl_580 fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.aux_sym_7314.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩
structure aux_sym_8064 (k : ℕ) where
  M : ℕ
  aux_sym_3979 : M.Coprime p
  a : aux_sym_9729 e (3 * M)
  ha : a ∈ e.𝒜 (3 * M)
  U : aux_sym_1547 e
  φ : a.R →+* a.R
  I : aux_sym_10610 a U φ k
  aux_sym_4565 : AuxNs6498.Lift a φ
  nb : aux_sym_2733 a U I.x
variable {e} {k : ℕ} {J J' : aux_sym_8064 e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {E E' E₀ : AuxStruct153 e}
  {g g' c h s : aux_sym_4702 e} {𝔥 : aux_sym_10496}
abbrev aux_sym_8064.aux_sym_7508 (J : aux_sym_8064 e k) (z : J.U.S →+* e.W) := J.a.aux_sym_7508 ((e.ι.comp z).comp J.I.x)
theorem aux_sym_8064.aux_decl_215 (J : aux_sym_8064 e k) (z : J.U.S →+* e.W) : IsUnit (J.I.e.map z).det := aux_sym_1904 (aux_lem_10691 J.I.fr.1 z).1.1
theorem aux_lem_22595 (u : aux_sym_4323 e g = aux_sym_4323 e g') : g = g' := Matrix.map_injective (Subtype.val_injective.comp (aux_injective_lem_273 e.toLoc)) u
theorem aux_eq_lem_4373 : aux_sym_4323 e (1 : aux_sym_4702 e) = 1 := map_one (e.w.V.subtype.comp e.ι).mapMatrix
theorem aux_lem_27235 : AuxStruct26 D p α → AuxStruct26 D p β → AuxStruct26 D p (α * β) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul_left c, aux_lem_5129 b d⟩
theorem aux_lem_4445 : AuxStruct26 D p α → AuxStruct26 D p α⁻¹ := fun ⟨_, a, b⟩ => ⟨_, a, aux_lem_33225 b⟩
theorem aux_lem_6343 (h : aux_sym_10430 D D 1 α) : AuxStruct26 D p α := ⟨1, Nat.coprime_one_left p, h⟩
theorem aux_iff_lem_129 : z ∈ aux_sym_1797 J.I E₀ ↔ z ∈ J.U.aux_sym_4509 ∧ aux_sym_995 J.U (ringHomDef_110 J.I E₀ 1) z :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left ⟨fun h z _ o => h z o, fun h z o => h z o.1 o⟩)
theorem aux_iff_lem_918 : g ∈ aux_sym_4240 e k E₀ ↔ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149 ∧ ∀ J : aux_sym_8064 e k, ∀ z ∈ ringHomDef_110 J.I E₀ g, aux_sym_995 J.U (ringHomDef_110 J.I E₀ 1) z :=
  and_congr_right' ⟨fun h J _ o => (aux_iff_lem_129.1 (h _ J.aux_sym_3979 _ J.ha _ _ J.I J.aux_sym_4565 J.nb o)).2, fun h M c a m U φ I l n z o =>
    (aux_iff_lem_129 (J := ⟨M, c, a, m, U, φ, I, l, n⟩)).2 ⟨o.1, h ⟨M, c, a, m, U, φ, I, l, n⟩ z o⟩⟩

namespace AuxStruct224
variable (κ : AuxStruct224 e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem aux_decl_88 : aux_sym_4396 p e.W := aux_sym_8840 𝔥.aux_sym_7314 e.toLoc
theorem aux_sym_4565 : Lift p e.ringHomDef_149 := (𝔥.aux_sym_7314.2 p e.toLoc).2.2.2.1
theorem aux_decl_287 : p ≠ 2 := by have := κ.h3; omega
theorem aux_decl_7 (J : aux_sym_8064 e k) : (e.aux_sym_78 J.a J.φ).AuxNs149 p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.aux_sym_2674; ((h _ _ J.ha).2 _ J.aux_sym_4565).1
variable (P : AuxNs4262 p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : AuxStruct76 e.s.N e.s.m R} (o : a.AuxNs149 p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, aux_sym_7528 p e.H a φ x G) ∧ ∀ G, aux_sym_7528 p e.H a φ x G → aux_sym_1456 p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : aux_sym_5046 e.s.N A} (b : aux_sym_7528 p e.H (e.aux_sym_78 J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : AuxNs6441 e.H e.μ ε)
  (t : AuxNs4126 p e.H e.μ k G') (o : AuxNs4985 φ G G' ε)
include b u f t o
theorem aux_sym_1126 : AuxNs4985 φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.aux_sym_5134
  of_ring_hom_lem_234 κ.aux_decl_88.1 P κ.aux_decl_287 (κ.aux_decl_7 J) J.I b ((((h _ _ _ (κ.aux_decl_7 J) _ rfl _ J.U κ.aux_decl_88 κ.aux_sym_4565).2 k J.I).2 A φ v G P l b).1 (aux_lem_16016 u f (aux_lem_11199 t) o))
theorem aux_sym_5923 (q : (aux_sym_6695 p A).IsPrime) : ∃ x : aux_sym_5046 _ (ZMod (p ^ k)), aux_sym_7783 p k (J.I.e.map v) (aux_sym_7081 A x * ε) :=
  (aux_sym_6944 κ.aux_decl_88.1 P l (aux_sym_8164 e.toAuxStruct242) q t (of_ring_hom_lem_100 v J.I.ok.2.2) (aux_sym_3805 (aux_decl_667 J.I.fr.2.1 v) (aux_lem_100 f (aux_sym_1904 u)))
    (aux_lem_2262 (aux_lem_28022 u o) (κ.aux_sym_1126 P l b u f t o))).imp fun _ h =>
      aux_lem_28918 (aux_lem_21491 (nonsing_inv_mul_cancel_right _ _ (aux_sym_1904 u)).symm) (aux_sym_7422 ε h)
omit P l b u f t o

theorem trans (s : z ∈ J.U.aux_sym_4509) (s' : z' ∈ J'.U.aux_sym_4509) (hβ : AuxStruct26 D p β) (on : J.aux_sym_7508 z y E) (aux_sym_10396 : J'.aux_sym_7508 z' (aux_sym_79 β y) E')
    (hc : E' * aux_decl_38 β = aux_sym_4323 e c * E) (hh : aux_sym_7783 p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : aux_sym_7783 p k (h * g) g')
    (L : aux_sym_5268 J.U (ringHomDef_110 J.I E₀ g) z) : aux_sym_5268 J'.U (ringHomDef_110 J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, aux_sym_3549⟩ := κ.aux_sym_2674
  obtain ⟨_, cn⟩ := κ.aux_sym_5134
  obtain ⟨M, aux_sym_3979, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, aux_sym_3558, h_step_22254, t1, t2, h_step_49312, h_step_12478, rfl, rfl, h_step_6862⟩ :=
    (sp _ J.aux_sym_3979 _ J.ha _ J'.aux_sym_3979 _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on aux_sym_10396 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.aux_sym_7508 (v.comp x) y E := fun v j => b.ex _ _ _ _ h_step_6862 fun r d => by
    obtain ⟨t, u⟩ := ((n M aux_sym_3979 b hb).1 r d).2 T.S T.j x T.pad aux_sym_3558
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M aux_sym_3979 b hb _ J.aux_sym_3979 _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (aux_lem_6343 aux_lem_5485) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨aux_sym_8753, -⟩, f2, -, c2, -⟩ := (sp M aux_sym_3979 b hb _ J'.aux_sym_3979 _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, aux_sym_7635, aux_sym_4725, -⟩ := ((cn _ _ _ (κ.aux_decl_7 J) _ rfl _ J.U κ.aux_decl_88 κ.aux_sym_4565).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have aux_sym_4565 := I.ok.1.pad.2
  obtain ⟨⟨ψ, h_step_54460⟩, ok⟩ := aux_sym_3549 _ b hb
  obtain ⟨G₁, h_step_8499⟩ := (κ.ex T.pad aux_sym_4565 (ok ψ h_step_54460).1 x).1
  obtain ⟨G₂, h_step_45563⟩ := (κ.ex T.pad aux_sym_4565 (κ.aux_decl_7 J') (ρ.comp J'.I.x)).1
  replace c1 : AuxNs4985 I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad aux_sym_4565 ⟨ψ, h_step_54460, h_step_8499⟩ ⟨_, J.aux_sym_4565, by
    rw [aux_sym_7635, ← h_step_49312] at fb; exact fb⟩
  replace c2 : AuxNs4985 I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad aux_sym_4565 ⟨ψ, h_step_54460, h_step_8499⟩ ⟨_, J'.aux_sym_4565, by
    rw [← h_step_12478] at h_step_45563; exact h_step_45563⟩
  replace aux_sym_8753 : IsUnit (g₂.1.map x) := aux_sym_8753
  obtain ⟨m, hm⟩ := κ.aux_sym_5923 T.pad aux_sym_4565 h_step_45563 ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 aux_sym_8753))
    (aux_sym_3805 (aux_sym_3805 I.fr.2.1 f1) (aux_lem_100 f2 (aux_sym_1904 aux_sym_8753))) I.ok.2.2 (aux_lem_2262 (aux_lem_28022 aux_sym_8753 c2) (aux_lem_2262 c1 c0)) aux_sym_3558
  have aux_sym_1492 := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (aux_sym_1904 aux_sym_8753)
  rw [mul_assoc I.e, aux_sym_4725] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm aux_sym_1492
  have ev : ∀ v : T.S →+* e.W, aux_sym_7783 p k (J'.I.e.map (v.comp ρ)) (aux_sym_7081 _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := aux_lem_25242 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, aux_lem_13290] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.aux_sym_7508 ((e.ι.comp v).comp x) y E → ∃ F F', J.aux_sym_7508 (v.comp π) y F ∧ J'.aux_sym_7508 (v.comp ρ) (aux_sym_79 β y) F' ∧
      aux_sym_4323 e (q.map v) * (F' * aux_decl_38 β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := aux_eq_lem_8421 κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, aux_sym_6438⟩ := aux_eq_lem_8421 κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, h_step_49312, aux_lem_7875] at a1
    rw [RingHom.comp_assoc, h_step_12478] at a3
    rw [aux_eq_lem_8533, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, aux_sym_6438, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((aux_sym_561 _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, aux_sym_1492]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ h_step_6862
  rw [aux_sym_9219 κ.h3 (Dvd.intro _ rfl) a1 on, aux_sym_9219 κ.h3 (Dvd.intro _ rfl) a2 aux_sym_10396, hc, ← Matrix.mul_assoc, ← aux_sym_561] at a3
  have m1 : aux_sym_7783 p k (aux_sym_7081 _ m) h := by
    have := aux_sym_7422 (J.I.e.map (w.comp π))⁻¹ (aux_lem_28918 (aux_lem_28225 (aux_sym_7422 c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, aux_lem_22595 (eq_of_complex_lem_511 on (a3.trans (by rw [aux_eq_lem_4373, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.aux_decl_215 _), mul_nonsing_inv_cancel_right _ _ (J.aux_decl_215 _)] at this
  refine push κ.aux_decl_88 𝔥.aux_sym_4847 𝔥.aux_sym_5086 (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨h_step_22254, fun _ => rfl⟩ aux_sym_3558 ?_ (pull κ.aux_decl_88 𝔥.aux_sym_4847 𝔥.aux_sym_5086 hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, h_step_24966, e₂, c₂⟩
  obtain ⟨y₂, E₃, h_step_49907⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ h_step_49907
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ h_step_24966).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp h_step_22254).trans s, β * (aux_sym_5088 γ * β₀), F', ε * q.map v, aux_lem_27235 hβ (aux_lem_27235 (aux_lem_6343 (aux_lem_11085 hγ)) b₀), by
    rwa [aux_lem_12298, aux_lem_12298, aux_eq_lem_2869], ?_, aux_lem_28918 (ev v) (aux_lem_28918 (aux_sym_7422 _ m1) (aux_lem_28918 (aux_lem_30639 h (aux_sym_7422 _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← complex_eq_lem_569, aux_sym_561, aux_eq_lem_12289, aux_eq_lem_12289]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact aux_sym_7422 _ hg
end AuxStruct224

end aux_sym_6671.aux_sym_6390.AuxNs3383
