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
import Proofs.Matrix.MatrixRingHomComplexEq4
import Proofs.Matrix.MatrixLinearMapRingHomNeZero
import Proofs.Matrix.MatrixRingHomComplexEq5
import Proofs.Matrix.MatrixComplexComputableNeZero
import Proofs.Matrix.MatrixRingHomSubringEq
import Proofs.General.AuxModule40
import Proofs.Complex.RingHomComplexEq
import Proofs.MvPolynomial.MvpolyComplexEq

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : aux_sym_9092 n → k}
  {U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n}

theorem aux_mem_lem_544 {a : aux_sym_9092 n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ AuxStruct291 n) : N • a ∈ AuxStruct291 n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem aux_eq_lem_11180 (h : AuxNs5024 r E θ) (τ : RingAut k) (A : aux_sym_2950.aux_decl_536 E θ τ N U)
    (u : ∀ l ∈ AuxStruct291 n, ∃ l' ∈ AuxStruct291 n, U l = l + 32 • l') (d : 4 ∣ N) {a : aux_sym_9092 n} (ha : N • a ∈ AuxStruct291 n)
    (b : aux_sym_6119 n 4) : τ (aux_sym_10744 4 E θ a b) = aux_sym_10744 4 E θ (U a) b := by
  have m := MvpolyMatrixNs4.aux_mem_lem_1292 four_ne_zero b
  have m₁ : N • (4 • a) ∈ AuxStruct291 n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := aux_mem_lem_544 d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (aux_sym_9366 b) = aux_sym_9366 b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := AuxNs4764.aux_eq_lem_15078 m hl
  rw [aux_sym_10744, aux_sym_10744, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.aux_sym_5201 _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (aux_sym_4960 (aux_sym_9366 b) (4 • U a))), ← MvpolyMatrixNs4.aux_eq_lem_5100 h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, aux_sym_9366 b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [aux_sym_4960, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem aux_eq_lem_10148 (h : AuxNs5024 r E θ) (z : N ≠ 0) {a : aux_sym_9092 n} (ha : N • a ∈ AuxStruct291 n) :
    ∃ b : aux_sym_6119 n N, θ a ^ (2 * N) = θ (aux_sym_9366 b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 z ha
  obtain ⟨s, t, hs, ht⟩ := AuxNs4764.aux_eq_lem_15078 (MvpolyMatrixNs4.aux_mem_lem_1292 z b) hb
  refine ⟨b, ?_⟩
  have := MvpolyMatrixNs4.aux_sym_9832 h (Finset.range (2 * N)) fun _ => (a - aux_sym_9366 b).1 ⬝ᵥ (a - aux_sym_9366 b).2 + aux_sym_4960 (aux_sym_9366 b) (a - aux_sym_9366 b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (aux_sym_9366 b) a, h.aux_sym_5201 _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (MvpolyMatrixNs4.aux_eq_lem_5100 h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, MvpolyMatrixNs4.aux_eq_lem_9959 (N • aux_sym_9366 b), map_nsmul, LinearMap.smul_apply, ← MvpolyMatrixNs4.aux_eq_lem_9959, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : aux_sym_4014 →+* ℂ} {E : ℚ → aux_sym_4014} {L : AuxStruct297} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : aux_sym_9092 (Fin g) → aux_sym_4014}

theorem aux_eq_lem_11976 (h : aux_sym_6412 e Ω c E θ) (a : aux_sym_9092 (Fin g)) (b : aux_sym_6119 (Fin g) 4) :
    AuxNs2092.K.aux_sym_317 4 Ω (aux_sym_152 a) b = c * e (aux_sym_10744 4 E θ a b) := by
  rw [← aux_sym_2950.T.aux_sym_4814.aux_eq_lem_11672, aux_sym_10744, aux_sym_10744, map_mul, h.ex, h.aux_sym_5344, mul_left_comm]

theorem aux_eq_lem_743 (h : aux_sym_6412 e Ω c E θ) {a a' : aux_sym_9092 (Fin g)} {x : aux_sym_4014}
    (p : aux_sym_10744 4 E θ a = x • aux_sym_10744 4 E θ a') : (a : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := aux_sym_2950.T.aux_sym_4814.inj h.sg (a := aux_sym_152 a) (a' := aux_sym_152 a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, aux_eq_lem_11976 h, aux_eq_lem_11976 h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AuxNs4764.aux_iff_lem_1106.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [aux_sym_152]

theorem aux_exists_lem_270 (h : aux_sym_6412 e Ω c E θ) (k : ∀ (τ : AuxNs181 L) (N : ℕ), N ≠ 0 → ∃ U, aux_sym_2950.aux_decl_536 E θ τ.1 N U ∧
    ∀ l ∈ AuxStruct291 (Fin g), ∃ l' ∈ AuxStruct291 (Fin g), U l = l + 32 • l') :
    ∃ Φ : AuxStruct247 L (Fin g), J.aux_sym_9593 E θ Φ ∧ AuxNs165 E θ Φ := by
  have aux_sym_5985 := aux_lem_29175 h
  let P : AuxNs181 L → aux_sym_9092 (Fin g) → aux_sym_9092 (Fin g) → Prop := fun τ a a' =>
    ∃ c : aux_sym_4014, c ≠ 0 ∧ (fun b => τ.1 (aux_sym_10744 4 E θ a b)) = c • aux_sym_10744 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => aux_eq_lem_743 h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, aux_sym_3129, q'⟩ := aux_sym_7730.aux_sym_5201 aux_sym_5985 aux_sym_5985 (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 aux_sym_3129, by rw [p, q', mul_smul]⟩
  have aux_sym_5807 : ∀ (τ : AuxNs181 L) (N : ℕ), N ≠ 0 → ∃ U, aux_sym_2950.aux_decl_536 E θ τ.1 N U ∧
      ∀ a, N • a ∈ AuxStruct291 _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : aux_sym_9092 (Fin g)}, N • a ∈ AuxStruct291 _ → (4 * N) • a ∈ AuxStruct291 _ := aux_mem_lem_544 (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact aux_eq_lem_11180 aux_sym_5985.aux_sym_2332 τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : AuxNs181 L) (a : aux_sym_9092 (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨U, -, u⟩ := aux_sym_5807 τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : AuxNs181 L, ∃ ψ : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)), ∀ a : aux_sym_9092 (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (AuxStruct291 _) (AddMonoidHom.mk' (fun a => (f τ a : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := AuxNs4764.aux_lem_29426 a
      obtain ⟨m', m1, hm'⟩ := AuxNs4764.aux_lem_29426 b
      obtain ⟨U, -, u⟩ := aux_sym_5807 τ (m * m') (mul_ne_zero m0 m1)
      have ha := aux_mem_lem_544 (dvd_mul_right m m') hm
      have hb := aux_mem_lem_544 (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := aux_sym_5807 τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : aux_sym_9092 (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : AuxStruct247 L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, aux_sym_3731, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, h_step_5294, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 aux_sym_3731) h_step_5294,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (aux_sym_5807 τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : aux_sym_6119 (Fin g) N × aux_sym_6119 (Fin g) 4 => aux_sym_10744 4 E θ (aux_sym_9366 p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := MvpolyMatrixNs52.aux_mem_lem_2344 z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem number_field_matrix_ne_zero_lem_4 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : aux_sym_4014 →+* ℂ) (E : ℚ → aux_sym_4014) (L : AuxStruct297) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : aux_sym_6119 (Fin g) (R g) → aux_sym_4014), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    aux_sym_4990 Ω → (∀ b, aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) = c * e (y b)) → ∃ (θ : aux_sym_9092 (Fin g) → aux_sym_4014) (Φ : AuxStruct247 L (Fin g)),
      aux_sym_3574 E θ Φ ∧ aux_sym_6412 e Ω c E θ ∧ AuxNs165 E θ Φ ∧ ∀ b, θ (aux_sym_9366 b) = y b := by
  obtain ⟨R, aux_sym_2847, hR⟩ := aux_decl_3
  refine ⟨R, aux_sym_2847, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.aux_ne_zero_lem_1108 (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (aux_sym_152 0) (funext fun b => by
      rw [← aux_sym_2950.T.aux_sym_4814.aux_eq_lem_11672, aux_sym_10744, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := aux_lem_20576 s one_ne_zero
  choose θ hθ using fun a : aux_sym_9092 (Fin g) => show ∃ w, e w = aux_sym_4578 Ω (aux_sym_152 a) / c by
    obtain ⟨m, m0, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨w, hw⟩ : (aux_sym_4578 Ω (aux_sym_152 a) / c) ^ (2 * m) ∈ e.range := by
      refine mem_of_complex_lem_47 ((Set.finite_range
        fun b : aux_sym_6119 (Fin g) m => (aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := aux_eq_lem_10148 tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine eq_of_ring_hom_complex_lem_95 e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have aux_sym_5355 : aux_sym_6412 e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have aux_sym_5223 : ∀ b, θ (aux_sym_9366 b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable aux_sym_4014 := Set.countable_univ_iff.1 ((Algebraic.countable ℚ aux_sym_4014).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := aux_exists_lem_270 (L := L) aux_sym_5355 fun τ N aux_sym_3759 => by
    obtain ⟨σ, hσ⟩ := AuxNs2092.K.aux_eq_lem_4319 e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N aux_sym_3759
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : aux_sym_4014 →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases aux_sym_3129 : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd aux_sym_3129 n⟩
    obtain ⟨m, hm⟩ := AuxNs4053.prime_lt_of_number_field_lem (M := L) (z := ⟨y b, l₂ b⟩) fun q => aux_sym_3129 (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L aux_sym_4014))⟩
  refine ⟨θ, Φ, J.aux_lem_10240 aux_sym_5355 c0 lc ⟨2 + ∑ b, m b, ?_⟩, aux_sym_5355, co, aux_sym_5223⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine aux_sym_4975 (aux_lem_29175 aux_sym_5355) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (AuxNs796.aux_sym_2835 h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [aux_sym_5223]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases aux_sym_3129 : y b'' = 0
  · simp [aux_sym_3129]
  · exact (u _ aux_sym_3129).le

end aux_sym_4240.K

end
