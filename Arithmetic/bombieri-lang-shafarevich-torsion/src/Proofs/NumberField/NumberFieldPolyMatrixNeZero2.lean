import Proofs.NumberField.NumberFieldMatrixRingHom
import Proofs.NumberField.NumberFieldMatrixLinearMapEq

namespace AuxNs4304

open Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_1701.MvpolyMatrixNs4 Polynomial aux_sym_4240 aux_sym_4240.K aux_sym_4240.K.aux_sym_11009

theorem aux_lem_27838 {L : AuxStruct297} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : aux_sym_4014 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r) (u : AuxStruct77 ε fun b : aux_sym_6119 (Fin g) r => X.θ (aux_sym_9366 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : aux_sym_9092 (Fin g) → F), aux_sym_4644 E' θ' ∧
      AuxNs2836 2 θ' ∧ AuxNs5902 E' ∧ ∀ τ q, q ≠ 0 → ringHomPrimeNormDef_7 ε q τ.1 → aux_decl_496 X.Φ τ 32 → ∀ a a' : aux_sym_9092 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, aux_sym_10744 4 E' θ' a b ^ q = c * aux_sym_10744 4 E' θ' a' b := by
  have h := aux_lem_29175 X.aux_sym_5355
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ε
  obtain ⟨m, ϑ, m0, hθ, aux_sym_8905⟩ := aux_ne_zero_lem_65 hR hρ t h h_step_43086 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_57 h s).le⟩
  have k := of_ring_hom_subring_lem_2 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := aux_ne_zero_lem_249 (F := F) t
  have s := k.aux_sym_251 t' h_step_43086 r₀ aux_sym_8905
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : aux_sym_4644 (fun s => ε (E s)) fun a => ε (ϑ a) := of_ring_hom_subring_lem_2 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : aux_sym_6119 (Fin g) 4, ε (ϑ (a + aux_sym_9366 b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.aux_sym_5355.sg.aux_ne_zero_lem_1108 (m := 4) (by decide) four_ne_zero (aux_sym_152 ((4 : ℚ)⁻¹ • a)))
    rw [aux_sym_2264.aux_eq_lem_931 X.aux_sym_5355, aux_sym_10744, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := aux_lem_10829 k t' s fun a => by
    obtain ⟨b, o⟩ := norm_eq_lem_109 k' two (norm_eq_lem_57 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.aux_sym_5355.ex, AuxNs2092.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : aux_sym_9092 (Fin g) → aux_sym_6119 (Fin g) 4 → R,
      (∀ a b, aux_sym_10744 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, aux_sym_10744 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (aux_sym_4960 (aux_sym_9366 b) (4 • a)) * ϑ (4 • a + aux_sym_9366 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [aux_sym_10744, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := aux_sym_7528.aux_eq_lem_1995 X fx u
  simp only [v]
  refine (aux_ne_zero_lem_474 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using aux_ne_zero_lem_51 k s' a)
    (by simpa only [v] using aux_ne_zero_lem_51 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : AuxStruct297} [NumberField L] {e : aux_sym_4014 →+* ℂ} {E : ℚ → aux_sym_4014} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : aux_sym_4014 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r)
include t r₀ h_step_43086

theorem aux_lem_15885 (u : AuxStruct77 ε fun b : aux_sym_6119 (Fin g) r => X.θ (aux_sym_9366 b)) {τ} (f : ringHomPrimeNormDef_7 ε 1 τ.1)
    (fx : aux_decl_496 X.Φ τ 32) {N} (n : ¬ p ∣ N) : aux_decl_496 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := aux_lem_27838 X t r₀ h_step_43086 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (aux_sym_11009.inj h (aux_ne_zero_lem_249 t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem aux_lem_15298 (u : ∀ τ : AuxNs181 L, ringHomPrimeNormDef_7 ε 1 τ.1 → ∀ j, aux_decl_496 X.Φ τ (2 ^ j)) :
    AuxStruct77 ε fun b : aux_sym_6119 (Fin g) r => X.θ (aux_sym_9366 b) := fun c => by
  obtain ⟨a, -, z, m⟩ := norm_ne_zero_of_ring_hom_prime_lem_2 X.aux_sym_7835 X.aux_sym_5355 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (aux_sym_9366 c)).2
  obtain ⟨d, hd⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 r₀ (c := aux_sym_9366 c + b) (by
    rw [smul_add]
    exact add_mem (MvpolyMatrixNs52.aux_mem_lem_1292 r₀ c) (aux_mem_lem_679 (.trans (by decide) h_step_43086) hb))
  have := (aux_lem_29175 X.aux_sym_5355).aux_sym_2332.aux_sym_5201 (aux_sym_9366 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, norm_eq_lem_57 (aux_lem_29175 X.aux_sym_5355), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (aux_mem_lem_679 (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end AuxNs4304
