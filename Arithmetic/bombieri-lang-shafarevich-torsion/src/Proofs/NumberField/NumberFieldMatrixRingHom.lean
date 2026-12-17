import Proofs.Polynomial.PolyMatrixNormEq
import Proofs.Polynomial.PolyMatrix
import Proofs.Matrix.MatrixRingHomSubringEq

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module

noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

theorem of_ring_hom_prime_lem_2 {L : AuxStruct297} {p q : ℕ} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} {γ : AuxNs181 L} (f : ringHomPrimeNormDef_7 ι q γ.1)
    (r : ℕ) : ringHomPrimeNormDef_7 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.aux_eq_lem_12631 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem ne_zero_of_number_field_ring_hom_lem_2 {n : Type} [Fintype n] [DecidableEq n] {L : AuxStruct297} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : AuxNs181 L, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ j, aux_decl_496 Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : aux_sym_9092 n → F), aux_sym_4240.K.aux_sym_4644 E θ ∧ (2 : F) ≠ 0 ∧ AuxNs2836 2 θ ∧ ∀ (τ : AuxNs181 L) q, q ≠ 0 → ringHomPrimeNormDef_7 ι q τ.1 →
        aux_decl_496 Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : aux_sym_9092 n, Y.Φ τ a = a' →
          ∃ c, ∀ b, aux_sym_1701.aux_sym_10744 4 E θ a b ^ q = c * aux_sym_1701.aux_sym_10744 4 E θ a' b := by
  have h := K.aux_lem_29175 Y.aux_sym_5355
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ι
  obtain ⟨a₀, -, m₀, aux_sym_4537⟩ := norm_ne_zero_of_ring_hom_prime_lem_2 Y.aux_sym_7835 Y.aux_sym_5355 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : aux_sym_9092 n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (aux_sym_4537 a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.norm_eq_lem_57 h s).le⟩, fun _ => rfl⟩
  have k := K.of_ring_hom_subring_lem_2 ρ h m₀ hw hθ
  have s : AuxNs2836 2 fun a => ρ (ϑ a) := fun a => (aux_sym_4537 a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.aux_ne_zero_lem_249 (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : aux_sym_9092 n → aux_sym_6119 n 4 → R,
      (∀ a b, aux_sym_1701.aux_sym_10744 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, aux_sym_1701.aux_sym_10744 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (aux_sym_4960 (aux_sym_9366 b) (4 • a)) * ϑ (4 • a + aux_sym_9366 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [aux_sym_1701.aux_sym_10744, hw, hθ (4 • a + aux_sym_9366 b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := aux_eq_lem_1995 Y fx v
  simp only [v₁]
  refine (K.aux_ne_zero_lem_474 hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.aux_sym_11009.aux_ne_zero_lem_51 k s a) (by simpa only [v₁] using K.aux_sym_11009.aux_ne_zero_lem_51 k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end aux_sym_4240.aux_sym_7528
