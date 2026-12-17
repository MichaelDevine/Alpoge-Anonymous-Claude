import Proofs.Matrix.MatrixSubmoduleLinearMap119
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G

theorem aux_sym_173 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_4651 : aux_sym_7320.aux_sym_2197) (aux_sym_9222 : aux_sym_6091.auxDef_6249) (aux_sym_10434 : aux_sym_6091.aux_sym_4364) (aux_sym_5145 : aux_sym_6091.auxDef_11669) : AuxNs335 := by
  intro g r
  obtain ⟨κ, hκ⟩ := aux_sym_4651 g 1 one_pos
  obtain ⟨C, hC, hT⟩ := aux_sym_9222 g
  obtain ⟨cF, hF⟩ := aux_sym_10434 g
  obtain ⟨c₂, h₂⟩ := aux_sym_5145 g
  obtain ⟨e, he⟩ := aux_le_lem_373 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS aux_sym_2720 hq h0 hm hb hact aux_sym_7754 hε aux_sym_4595
  have aux_sym_9307 : ∀ τ, aux_sym_9078.aux_sym_7570 𝔥 τ → aux_sym_9078.aux_sym_5787 𝔥 τ := fun τ h => ((aux_sym_9088 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (aux_sym_9307 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (aux_sym_2720 hx)
  obtain ⟨v, aux_sym_6589⟩ := ((aux_sym_10256 g 𝔥 _ (aux_sym_9307 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_5404 : aux_sym_5701 (B ^ (e + 1)) v := by
    refine aux_lem_804 ((hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at aux_sym_4595
  generalize B ^ (e + 1) = X at x1 aux_sym_5404 aux_sym_4595
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_step_30061⟩ := hF (aux_sym_6091.aux_sym_7674 v)
  have hw : ∀ T ∈ aux_sym_10858 g r, aux_sym_5475.aux_sym_1184 (aux_sym_358 T) ∈ aux_sym_7103 g ∧ aux_sym_10930 (aux_sym_5475.aux_sym_1184 (aux_sym_358 T)) = aux_sym_822 (aux_sym_358 T) := fun T hT => by
    have e1 := (aux_sym_4350 g).1 (aux_sym_358 T) hT.2
    exact ⟨by change sym _ ∈ aux_sym_5808 g; rw [e1]; exact hT.2, congrArg aux_sym_822 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨aux_lem_804 (hS γ hγ).1 x1, aux_lem_804 (hS γ hγ).2 x1⟩) aux_sym_5404 _ hm (aux_lem_804 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).1 (le_trans (le_of_eq (by ring)) aux_sym_4595) fun γ ⟨L, aux_sym_3055, aux_sym_2416⟩ => by
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_7754 γ ⟨L, aux_sym_3055.trans (by nlinarith), aux_sym_2416⟩
      rw [← hact, ← (hw _ aux_sym_8407.1).2]
      refine ((h_step_30061 _ (hw _ aux_sym_8407.1).1).2 X _ hX (by rw [(hw _ aux_sym_8407.1).2]; exact aux_lem_804 aux_sym_8407.2.2.1 x1)).2 fun p q => ?_
      refine aux_sym_6691 (fun T => Φ (aux_sym_5475.aux_sym_1184 (aux_sym_358 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_step_30061 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact aux_lem_804 hT.2.2.1 x1)).1
          (iff_of_matrix_lem_4.2 aux_sym_5404) p q) fun T h => ?_
      rw [(h_step_30061 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (aux_sym_9307 _ (hq T h)) aux_sym_6589).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (aux_sym_9088 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((aux_sym_3490 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).2.2.2.1 _ (key τ hτ))⟩)

theorem aux_lem_11961 {G : ℕ} (γ : aux_sym_5458 G) {𝔩 h_step_24355 : Lie G} (h : aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) (hle : h_step_24355 ≤ 𝔩) : h_step_24355 = 𝔩 := by
  have e : ∀ A : AuxNs196 G ℚ, auxDef_13176 ℚ γ A = aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹ := fun A => by rw [← aux_eq_lem_16242]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨aux_sym_345 γ.1 * A.1 * (aux_sym_345 γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← aux_eq_lem_3584 γ A.1, ← aux_eq_lem_3584 γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => auxDef_13176 ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : aux_sym_345 γ.1 * B.1 * (aux_sym_345 γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem aux_sym_2815 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (aux_sym_2479 : auxDef_8500) : auxDef_11606 := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_sym_2479 g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ aux_sym_10014 ⊥ T, auxDef_13176 ℚ (ρ γ) x ∈ aux_sym_10014 ⊥ T := fun γ hγ x hx => by
    have a1 := (((aux_sym_8362 g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.aux_lem_26489.1 (aux_sym_6544 (n1.aux_lem_26489.2 (h γ hγ)))
    have a3 := (aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 _ (D.aux_sym_5410 γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (aux_sym_1247 (g + r)).1] at a3
    have aux_sym_6438 := aux_lem_11961 _ a3 (sup_le (((aux_sym_8362 g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have aux_sym_6135 := (aux_sym_9071 _ (D.aux_sym_5410 γ).1 x).1 hx
    rw [aux_sym_10014, aux_sym_6438, ← aux_eq_lem_16242] at aux_sym_6135
    exact aux_sym_6135
  have h2 : ∀ γ, ∀ x ∈ aux_sym_10014 ⊥ T, auxDef_13176 ℚ (ρ γ) x ∈ aux_sym_10014 ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, aux_sym_10022]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, aux_sym_2938]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (aux_sym_8362 g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => aux_sym_1186 x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ aux_sym_13 (aux_sym_10014 ⊥ T) := D.mon (aux_sym_10014 ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((aux_sym_8362 g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end aux_sym_2832.aux_sym_7288.aux_sym_7279
