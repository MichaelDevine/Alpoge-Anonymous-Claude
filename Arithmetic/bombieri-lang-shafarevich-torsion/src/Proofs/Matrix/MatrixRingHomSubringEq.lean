import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.Matrix.MatrixLocalizationRingHom
import Proofs.Matrix.MatrixLinearMapNormNeZero

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : AuxStruct297}
  {ε : aux_sym_4014 →+* PadicAlgCl p} {E : ℚ → aux_sym_4014} {θ θ' : aux_sym_9092 n → aux_sym_4014} {Φ Φ' : AuxStruct247 L n} {τ : AuxNs181 L}

theorem aux_eq_lem_3699 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : aux_sym_9092 n} (h : m • a ∈ AuxStruct291 n) :
    ∃ (b : aux_sym_6119 n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : aux_sym_9092 n → k}, aux_sym_4644 E θ →
      θ a = E s * θ (aux_sym_9366 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := MvpolyMatrixNs4.aux_iff_lem_550.1 (show (m * c) • a ∈ AuxStruct291 n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := MvpolyMatrixNs4.aux_lem_30983 z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.aux_sym_2332.aux_sym_5201 (aux_sym_9366 b) _ l)⟩

theorem aux_mem_lem_1334 {a a' : aux_sym_9092 n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ AuxStruct291 n) : N • a' ∈ AuxStruct291 n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem norm_eq_lem_57 (h : aux_sym_4644 E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [MvpolyMatrixNs4.aux_sym_3256 h.aux_sym_2332]
    | succ N ih => rw [pow_succ, ih, ← h.aux_sym_2332.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    MvpolyMatrixNs4.aux_eq_lem_5100 h.aux_sym_2332] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem aux_ne_zero_lem_1160 {k : Type} [Field k] {E : ℚ → k} {θ : aux_sym_9092 n → k} (h : aux_sym_4644 E θ) (s : aux_sym_5458 θ) {a : aux_sym_9092 n}
    (d : aux_sym_2073 a) : ∃ b, aux_sym_10744 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := MvpolyMatrixNs4.aux_iff_lem_550.1 (show 4 • l ∈ AuxStruct291 n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := MvpolyMatrixNs4.aux_lem_30983 four_ne_zero e
  have := h.aux_sym_2332.aux_sym_5201 (4 • a + aux_sym_9366 b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (MvpolyMatrixNs4.aux_ne_zero_lem_626 h.aux_sym_2332 _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring aux_sym_4014} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem aux_ne_zero_lem_249 : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem eq_of_norm_lem_12 (h : aux_sym_4644 E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : aux_sym_4014} (m0 : m ≠ 0)
    (b : ∀ b : aux_sym_6119 n r, ‖ε (θ (aux_sym_9366 b) / m)‖ ≤ 1) : ∃ ϑ : aux_sym_9092 n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    aux_ne_zero_lem_249 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := aux_eq_lem_3699 z ((by norm_num : 2 ∣ 8).trans d) (MvpolyMatrixNs4.aux_mem_lem_1292 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, norm_eq_lem_57 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem aux_eq_lem_12631 (f : ringHomPrimeNormDef_7 ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : aux_sym_4014) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem aux_ne_zero_lem_474 {ι : Type} (q₀ : q ≠ 0) (f : ringHomPrimeNormDef_7 ε q τ.1) {x x' : ι → R} {κ : aux_sym_4014}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_step_29649 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := aux_eq_lem_12631 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_step_29649⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := aux_eq_lem_12631 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_step_29649⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem aux_ne_zero_lem_738 {e : ℚ → R} {ϑ : aux_sym_9092 n → R} {m : aux_sym_4014} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : aux_sym_4644 (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : aux_sym_5458 fun a => ρ (ϑ a))
    (c : AuxNs165 E θ Φ) (q₀ : q ≠ 0) (f : ringHomPrimeNormDef_7 ε q τ.1) {a a' : aux_sym_9092 n} (d : aux_sym_2073 a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, aux_sym_10744 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * aux_sym_10744 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : aux_sym_9092 n → aux_sym_6119 n 4 → R,
      (∀ a b, aux_sym_10744 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, aux_sym_10744 4 E θ a b = m * x a b :=
    ⟨fun a b => e (aux_sym_4960 (aux_sym_9366 b) (4 • a)) * ϑ (4 • a + aux_sym_9366 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [aux_sym_10744, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine aux_ne_zero_lem_474 hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using aux_ne_zero_lem_1160 k s d)
    (by simpa only [v] using aux_ne_zero_lem_1160 k s (d.imp fun j => aux_mem_lem_1334 u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem aux_ne_zero_lem_65 (h : aux_sym_4644 E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : AuxStruct77 ε fun b : aux_sym_6119 n r => θ (aux_sym_9366 b)) :
    ∃ (m : aux_sym_4014) (ϑ : aux_sym_9092 n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ aux_sym_3755 fun b : aux_sym_6119 n r => ρ (ϑ (aux_sym_9366 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, aux_sym_4537⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := eq_of_norm_lem_12 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact aux_sym_4537 b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (aux_sym_9366 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem of_ring_hom_subring_lem_2 {R : Subring aux_sym_4014} {F : Type} [Field F] (ρ : R →+* F) (h : aux_sym_4644 E θ) {e : ℚ → R} {ϑ : aux_sym_9092 n → R}
    {m : aux_sym_4014} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    aux_sym_4644 (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  aux_sym_4644.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : aux_sym_4644 E θ) (c : AuxNs165 E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : AuxStruct77 ε fun b : aux_sym_6119 n r => θ (aux_sym_9366 b))
include h c t d z u

theorem aux_sym_4975 (f : ringHomPrimeNormDef_7 ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := AuxNs4764.aux_sym_195 ε
  obtain ⟨m, ϑ, m0, hθ, aux_sym_8905⟩ := aux_ne_zero_lem_65 hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_57 h s).le⟩
  have k := of_ring_hom_subring_lem_2 ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := aux_ne_zero_lem_249 (F := F) t
  have s := k.aux_sym_251 t' d z aux_sym_8905
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, aux_sym_6643, hw⟩ := aux_ne_zero_lem_738 hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := aux_sym_2534 k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, aux_mem_lem_1334 e'.symm hy⟩).1
    ⟨w, aux_sym_6643, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end aux_sym_4240.K

end
