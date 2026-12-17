import Proofs.MvPolynomial.MvpolyMatrixIdealEq8
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom12
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 MvPolynomial
open Lie (AuxNs120)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
variable {p m : ℕ} {R A B W O κ' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing W] [CommRing O]
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {L N M : ℕ} {κ : aux_sym_5046 D.n (aux_sym_1633 p)}
theorem aux_lem_4877 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_638 : auxDef_7714) (aux_sym_4369 : auxDef_4890) (up : auxDef_11771) : ringHomDef_166 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 aux_sym_638 <| aux_lem_13796 aux_sym_4369 <| aux_lem_13796 up <| of_prime_lem_150 fun D 𝒞 p _ e _ h3 _ up _ aux_sym_4369 _ ⟨E₀, aux_sym_638⟩ M aux_sym_3979 a m O _ j φ ⟨o, _, _, k⟩ N a' m' c aux_sym_9701 η g κ x _ x' Γ aux_sym_7136 _ _ _ P i f h => by
  obtain ⟨U, x₀, t₀, u⟩ := aux_sym_21 aux_sym_10091 (aux_sym_8840 w e.toLoc) ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_lem_32148 a')
  obtain ⟨y₀, aux_sym_2778, rfl⟩ := u O j (x'.comp η) o.2
  obtain ⟨B, _, ι, ζ, h1, h2, h4, h5⟩ := aux_sym_10091 p _ _ U.S η aux_decl_168 ⟨c.aux_sym_6746, c.aux_sym_7045⟩ (aux_sym_4369 M aux_sym_3979 c aux_sym_9701 M aux_sym_3979 a' m' η g 1 aux_lem_1492 aux_sym_7136) x₀ U.pad.1
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := h5 O y₀ x' o.2 aux_sym_2778.symm
  have ev : ∀ (T : Type) [CommRing T] (z : B →+* T) (ξ : a.R →+* T) (Δ : aux_sym_5046 e.s.N T), (f.eval₂ (C.comp (ι.comp U.j)) (Sum.elim (X ∘ Sum.inl)
      (Sum.elim (C.comp ζ) fun l => (g⁻¹.1.map (C.comp ζ) * of fun r s => X (Sum.inr (r, s)) :
        aux_sym_5046 e.s.N (MvPolynomial (a.R ⊕ Fin e.s.N × Fin e.s.N) B)) l.1 l.2))).eval₂ z (Sum.elim ξ fun l => Δ l.1 l.2) =
      val e a c (z.comp (ι.comp U.j)) ξ (z.comp ζ) (g⁻¹.1.map (z.comp ζ) * Δ) f := fun T _ z ξ Δ =>
    (hom_eval₂ f _ (eval₂Hom z _) _).trans (congrArg₂ f.eval₂ (RingHom.ext fun _ => eval₂Hom_C _ _ _) (funext (by
      rintro (_ | _ | _) <;> simp [Matrix.mul_apply])))
  have aux_sym_1850 : ∀ (T : Type) [CommRing T] (z : c.R →+* T) (s : GL (Fin e.s.N) c.R) (Δ : aux_sym_5046 e.s.N T), s⁻¹.1.map z * (s.1.map z * Δ) = Δ :=
    fun T _ z s Δ => by rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero z) (map_one z), one_mul]
  have := aux_sym_6127 el aux_sym_2 cl (aux_sym_8840 w e.toLoc) ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ (aux_lem_32148 a') (U := U.up ι h1 h2) (x := ζ.comp η)
    (fun l => (DFunLike.congr_fun h4 _).trans (congrArg ι (t₀ l))) o k y (Sum.elim x fun l : Fin e.s.N × Fin e.s.N => (g.1.map (y.comp ζ) * Γ) l.1 l.2)
    {s | ∃ α r, ∃ (ξ : a.R →+* e.W) (Δ : aux_sym_5046 e.s.N e.W), s.2 = Sum.elim ξ (fun l : Fin e.s.N × Fin e.s.N => Δ l.1 l.2) ∧ aux_decl_482 e N α r ∧
      AuxNs2322 e N a a' κ α r (e.ι.comp ξ) (e.ι.comp s.1) (Δ.map e.ι)} i (fun F q => by
      have := of_ring_hom_coprime_lem_2 aux_sym_638 aux_sym_3979 m m' P i (rename (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) F) fun α r ξ aux_sym_444 Δ s t =>
        (q (aux_sym_444, _) ⟨α, r, ξ, Δ, rfl, s, t⟩).trans (dvd_of_eq (by
          rw [val, eval₂_rename]; exact congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))
      rw [val, eval₂_rename] at this
      exact this.trans (dvd_of_eq (congrArg (F.eval₂ _) (funext (by rintro (_ | _ | _) <;> rfl))))) _ (by
      rintro ⟨aux_sym_444, _⟩ ⟨α, r, ξ, Δ, rfl, s, t⟩ z q (rfl : _ = aux_sym_444)
      refine Dvd.dvd.trans (aux_lem_18726 e.toLoc ?_) (ev _ z ξ Δ).symm.dvd
      obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c aux_sym_9701 η g (e.ι.comp (z.comp ζ)) _ _ aux_sym_7136 t.2.1
      rw [map_pow, map_natCast, aux_eq_lem_13763, show z.comp (ι.comp U.j) = _ from q]
      refine h α r _ _ _ s (aux_lem_17054 h3 (dvd_mul_right _ _) aux_sym_7136 n ?_)
      rwa [← aux_sym_1850 _ (z.comp ζ) g⁻¹ Δ, Matrix.map_mul] at t)
  rwa [ev, aux_sym_1850] at this)
def ringHomDef_127 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 8)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ,
  AuxNs4262 p O → (aux_sym_6695 p O).IsMaximal → AuxNs5395 e N a a' κ j x x' Γ → aux_sym_7730 e a j x
theorem aux_lem_1519 (w : auxDef_6781) (el : aux_sym_8539) (aux_sym_2 : ringHomSumDef) (cl : auxDef_3369) (aux_sym_10091 : aux_sym_8415) (aux_sym_4847 : auxDef_12116) (aux_sym_638 : auxDef_7714) (nb : ringHomDef_182) : ringHomDef_127 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 aux_sym_638 <| aux_lem_13796 nb <| of_prime_lem_150 fun D 𝒞 p _ e _ h3 _ nb _ ⟨E₀, aux_sym_638⟩ M aux_sym_3979 a m a' m' N κ O _ j x x' Γ o k P => by
  obtain ⟨U, x₀, t₀, u⟩ := aux_sym_21 aux_sym_10091 (aux_sym_8840 w e.toLoc) ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_32148 a)
  obtain ⟨y₀, rfl, rfl⟩ := u O j x o.2
  obtain ⟨V, π, y, h1, h2, rfl⟩ := aux_sym_158 (aux_sym_8840 w e.toLoc) aux_sym_4847 o.2 k.isPrime y₀
  rw [h1.aux_sym_4775] at P ⊢
  by_contra n
  refine k.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  simpa using aux_sym_6127 el aux_sym_2 cl (aux_sym_8840 w e.toLoc) ⟨a.aux_sym_6746, a.aux_sym_7045⟩ (aux_lem_32148 a) (x := π.comp x₀) (fun l => (congrArg π (t₀ l)).trans (h1.2 l)) o k y _
    {s | ∃ r E, a.aux_sym_7508 (e.ι.comp s.1) r E} 1 (fun F q => of_ring_hom_coprime_lem_2 aux_sym_638 aux_sym_3979 m m' P 1 F fun α r ξ aux_sym_444 Δ _ ⟨_, _, E, _, t, _⟩ => q (ξ, _) ⟨r, E, t⟩) 1
    fun s ⟨r, E, t⟩ z q v => (n ⟨_, r, E, t, fun c d => by
      obtain ⟨b, hb⟩ := ((nb M aux_sym_3979 a m).1 c d).2 V.S V.j (π.comp x₀) V.pad h2
      exact ⟨b, congrArg e.ι ((DFunLike.congr_fun q b).symm.trans ((congrArg z hb).trans (DFunLike.congr_fun v c))),
        (congrArg y hb).symm⟩⟩).elim)
def ringHomDef_181 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 8)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => auxDef_2781 e fun a => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ x G k, aux_sym_8272 p φ φ (RingHom.id O) →
  aux_sym_7730 e a j x → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → ∃ (J : aux_sym_1547 e) (φ₀ : _) (I : aux_sym_10610 a J φ₀ k) (T : Type) (_ : CommRing T) (ψ : T →+* T)
    (i : O →+* T) (z : J.S →+* T), AuxNs6498.Lift a φ₀ ∧ aux_sym_2733 a J I.x ∧ aux_sym_8272 p φ ψ i ∧ i.comp x = z.comp I.x ∧ i.comp j = z.comp J.j
theorem aux_lem_5037 (w : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_7858 : mvpolyDetRingHomDef) (un : auxDef_7272) (nb : ringHomDef_182) (hf : ringHomDef_170) : ringHomDef_181 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 nb <| aux_lem_13796 hf <| of_prime_lem_150 fun D 𝒞 p _ e _ h3 _ hf _ nb M aux_sym_3979 a m O _ j φ x G k o P F u => by
  obtain ⟨-, ⟨U, x₀, n₀, q⟩, nb⟩ := nb M aux_sym_3979 a m
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := q O j x o.1.2 P
  obtain ⟨φ₀, l, -⟩ := id F
  obtain ⟨V, π, h1, h2, -, -, h5⟩ := (aux_sym_4847 p _ _ U (aux_sym_8840 w e.toLoc)).2.2.2.2.1 (aux_decl_814 e.H e.μ ((e.Φ a φ₀).map x₀))
  obtain ⟨v, rfl, -⟩ := h5 O y o.1.2 (eq_of_ring_hom_lem_158 y ▸ hf _ a m O φ _ G φ₀ o.1 o.2.2.1 l F u)
  obtain ⟨J, I, π', ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩, -⟩ := (nb V _ (n₀.pull h1)).2.2 φ₀ k l (h2.imp fun _ u => u.trans (eq_of_ring_hom_lem_158 π).symm)
  let := π'.toAlgebra
  have : Module.Finite V.S J.S := aux_sym_9222
  have := o.2.1.isPrime
  obtain ⟨Q, -, aux_sym_1323, aux_sym_1492⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((aux_sym_6695 p O).comap v) (⊥ : Ideal J.S) fun r h =>
    mem_span_singleton.2 (of_ring_hom_lem_150 v (aux_sym_8421 r ⟨0, (show π' r = 0 from h).trans (mul_zero _).symm⟩))
  obtain ⟨T, _, ψ, i, z, r1, r2, -⟩ := un.1 p _ _ O π' aux_decl_168 J.pad ((aux_sym_7858 p _ _ V (aux_sym_8840 w e.toLoc)).1 _ _ t1) φ v Q o aux_sym_1323 aux_sym_1492
  exact ⟨J, φ₀, I, T, _, ψ, i, z, l, t2 ▸ (n₀.pull h1).pull t1, r1, by rw [t2, ← RingHom.comp_assoc _ π', r2]; rfl,
    by rw [h1.aux_sym_4775, ← t1.aux_sym_4775, r2]; rfl⟩)
end aux_sym_6671.aux_sym_6390
