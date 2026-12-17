import Proofs.MvPolynomial.MvpolyMatrixIdealExists
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPolyLaurent12
import Proofs.Matrix.MatrixIdealRingHom6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_6650
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54 MvPolynomial
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : aux_sym_8950 p W m}
variable (w : aux_sym_4396 p W)
include w
end
variable {p : ℕ} {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : aux_sym_9729 e (3 * M)}
  {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
def ringHomDef_127 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 8)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, AuxNs4262 p O →
  (aux_sym_6695 p O).IsMaximal → AuxNs5395 e N a a' κ j x x' Γ → aux_sym_7730 e a' j x'
theorem aux_lem_1519 (w : auxDef_6781) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : auxDef_12116) (nb : ringHomDef_182) (aux_sym_638 : auxDef_7714) : ringHomDef_127 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 nb <| aux_lem_13796 aux_sym_638 <|
    of_prime_lem_150 fun D _ p _ e _ h3 _ ⟨E₀, aux_sym_638⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have aux_sym_8840 := aux_sym_8840 w e.toLoc
  obtain ⟨B, _, i, y, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_10091 p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ aux_decl_168 ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_sym_3403 a'.aux_sym_4369)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => aux_sym_8840.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : aux_sym_1547 e := ⟨B, i.comp C, fun l => i (X l), aux_sym_8407, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨aux_sym_7014, rfl⟩, -⟩ := aux_sym_9087 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun aux_sym_7014 _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := ring_hom_eq_lem_53 aux_sym_8840 aux_sym_4847 U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using aux_sym_2967 aux_sym_8840 aux_sym_2 cl a'.aux_sym_4369 (eq_of_ring_hom_lem_131 w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun aux_sym_5404 (X l)) z pa q Empty.elim
    (fun aux_sym_444 _ => ∃ ξ Γ', ringHomDef_130 (a := a) N a' κ ξ aux_sym_444 Γ') 1 (fun f k => by
      have := of_ring_hom_coprime_lem aux_sym_638 c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ aux_sym_444 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k aux_sym_444 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v aux_sym_8840.2.1.2 (aux_lem_4324 aux_sym_8840.2.1 aux_sym_8840.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.aux_sym_4775 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.aux_sym_4775 z') g).symm)
def auxDef_8054 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 27)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ aux_sym_8795 D p 3, ∀ κ₂ ∈ aux_sym_8795 D p 3,
  ∀ (U : aux_sym_1547 e) x x₂ Γ, aux_sym_4940 a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.aux_sym_4509, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → ringHomDef_130 N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    AuxNs5395 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem aux_sym_4278 (aux_sym_4243 : ringHomDef_26) (on : auxDef_13155) : auxDef_8054 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( aux_lem_13796 aux_sym_4243 <| aux_lem_13796 on <|
    of_prime_lem_150 fun D C p _ e _ h3 _ on _ aux_sym_4243 M aux_sym_3979 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (aux_sym_4243 M aux_sym_3979 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (aux_eq_lem_11743 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, aux_sym_9003, -, -, -, aux_sym_2799⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := aux_mem_lem_1823 (fun _ => aux_lem_12701 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [aux_sym_9219 h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (aux_lem_14134 l k₁ t))
    ⟨aux_lem_14134 l k₂ t₂, M, aux_sym_3979, a, m, a₂, m₂, U, x, x₂, _, F₂.aux_decl_314 (aux_lem_4726 s2), z, s, aux_lem_23012 (aux_lem_4726 s2) t₂⟩
    M aux_sym_3979 a₁ m₁ M aux_sym_3979 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [aux_lem_12298, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799] at v₂
  refine aux_lem_12674 ⟨aux_sym_5088 γ, _, aux_lem_14176 cd hb' k, aux_lem_11085 k, ?_, E₁, E₂, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ v₁, v₂, ?_⟩
  · have := aux_lem_707 (aux_iff_lem_890.1 k₁.2.2) (aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_24390 γ) (aux_lem_4726 t2)) (aux_eq_lem_7517 (p := p) (aux_sym_5088 γ) α ▸ s2))
    rwa [mul_assoc, aux_eq_lem_4967 h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : AuxStruct153 e => x * aux_decl_38 α⁻¹) w₂
    simp only [aux_eq_lem_12289, Matrix.mul_assoc, aux_eq_lem_4216 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end aux_sym_6671.aux_sym_6390.aux_sym_6650
