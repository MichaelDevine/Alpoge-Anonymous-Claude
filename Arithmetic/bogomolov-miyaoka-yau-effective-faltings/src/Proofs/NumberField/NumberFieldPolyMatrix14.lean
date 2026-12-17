import Proofs.NumberField.NumberFieldMvpolyMatrixExists2
import Proofs.Polynomial.PolyMatrixLocalization
import Proofs.NumberField.NumberFieldMvpolyPolyEq27
import Proofs.Matrix.MatrixDetTrace18
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs2

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

def auxDef_10726 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def auxDef_9068 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def listSumDef (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def listSumDef_13 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * auxDef_10726 N g B i
  let u' := fun i => M / N * auxDef_9068 N g B i
  let l := auxDef_10726 (N * M) g L
  let l' := auxDef_9068 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (listSumDef (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem list_sum_eq_lem_12 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem aux_eq_lem_12669 (b : auxDef_246 (Fin g) s) (i : Fin g) :
    auxDef_10726 s g (auxDef_12421 b) i = b.1 i ∧
      auxDef_9068 s g (auxDef_12421 b) i = b.2 i :=
  ⟨congrArg (fun c : auxDef_246 (Fin g) s =>
    (c.1 i : ℕ)) ((AuxNs3220.auxDef_188 g s).symm_apply_apply b),
    congrArg (fun c : auxDef_246 (Fin g) s =>
      (c.2 i : ℕ)) ((AuxNs3220.auxDef_188 g s).symm_apply_apply b)⟩

theorem aux_eq_lem_1191 {f f' : ℕ → ℕ} (b : auxDef_246 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    listSumDef s g f f' = auxDef_12421 b := by
  simp [listSumDef, list_sum_eq_lem_12, auxDef_12421, h]

theorem iff_of_matrix_complex_lem [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω)
    {W : ℕ → ℕ → ℂ}
    (aux_sym_7892 : ∀ r : auxDef_246 (Fin g) M,
      aux_sym_1156 M Ω r = W (listSumDef (N * M) g (auxDef_10726 M g (auxDef_12421 r))
      (auxDef_9068 M g (auxDef_12421 r))) 0) (l : auxDef_246 (Fin g) (N * M))
        (b : auxDef_246 (Fin g) N) :
    listSumDef_13 g N M (complexExpDef_7 (1 / M ^ 2)) W (auxDef_12421 l) (auxDef_12421 b) ↔
      aux_sym_296 N Ω (aux_decl_185 M (auxDef_12637 l)) b = W (auxDef_12421 l)
        (auxDef_12421 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : auxDef_246 (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have aux_sym_4111 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [aux_sym_4111, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : aux_decl_185 M (auxDef_12637 l) + auxDef_9866 b = auxDef_9866 r + aux_sym_1429
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : complexExpDef_7 t ^ n = complexExpDef_7 (n * t) := by
    rw [complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul, mul_left_comm]
  have col := aux_sym_7892 r
  simp only [listSumDef, list_sum_eq_lem_12, aux_eq_lem_12669] at col
  simp only [listSumDef_13, listSumDef, list_sum_eq_lem_12, aux_eq_lem_12669, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (ne_zero_of_complex_lem_14 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (ne_zero_of_complex_lem_14 _)), aux_eq_lem_15779 h, aux_decl_655, e,
    complex_eq_lem_394 h, ← aux_eq_lem_11303, ← eq_of_complex_lem_1045, ← mul_assoc,
    ← eq_of_complex_lem_1045, mul_right_comm, power, power, ← eq_of_complex_lem_1045, aux_sym_1156]
  congr 2
  simp only [auxDef_850, dotProduct, auxDef_9866, aux_sym_4111, aux_decl_185, aux_sym_1429,
    auxDef_12637, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem ring_hom_complex_iff_lem [NeZero M] {ζ : aux_sym_7787} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : aux_sym_7787 →+* ℂ, e ζ = complexExpDef_7 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (complexExpDef_7 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [complexExpDef_7]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Polynomial

theorem aux_lem_27838 {L : intermediateFieldDef_80} [NumberField L] {e E g} (X : MatrixRingHomComplexStruct2 L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : auxDef_6726 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r) (u : AuxNs3220.ringHomPrimeNormDef ε fun b : auxDef_246 (Fin g) r =>
      X.θ (auxDef_8180 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : auxDef_12653 (Fin g) → F),
      AuxNs3220.AuxNs3894 E' θ' ∧
      auxDef_5806 2 θ' ∧ auxDef_13039 E' ∧ ∀ τ q, q ≠ 0 → ringHomPrimeNormDef_2 ε q τ.1 →
        auxDef_13098 X.Φ τ 32 → ∀ a a' : auxDef_12653 (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, auxDef_12635 4 E' θ' a b ^ q = c * auxDef_12635 4 E' θ' a' b := by
  have h := AuxNs3220.of_ring_hom_complex_lem_39 X.aux_sym_5355
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := ring_hom_subring_iff_of_prime_lem ε
  obtain ⟨m, ϑ, m0, hθ, aux_sym_8905⟩ := AuxNs3220.aux_ne_zero_lem_893 hR hρ t h h_step_43086 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (AuxNs3220.norm_eq_lem_95 h s).le⟩
  have k := AuxNs3220.of_ring_hom_subring_lem_4 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := AuxNs3220.aux_ne_zero_lem_1116 (F := F) t
  have s := k.aux_lem_25680 t' h_step_43086 r₀ aux_sym_8905
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : AuxNs3220.AuxNs3894 (fun s => ε (E s)) fun a => ε (ϑ a) :=
    AuxNs3220.of_ring_hom_subring_lem_4 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : auxDef_246 (Fin g) 4, ε (ϑ (a + auxDef_8180 b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.aux_sym_5355.sg.aux_ne_zero_lem_59 (m := 4) (by
        decide) four_ne_zero (aux_sym_10426 ((4 : ℚ)⁻¹ • a)))
    rw [AuxNs4048.aux_eq_lem_5495 X.aux_sym_5355, auxDef_12635, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := AuxNs3220.aux_lem_32493 k t' s fun a => by
    obtain ⟨b, o⟩ :=
      AuxNs3220.norm_eq_lem_44 k' two (AuxNs3220.norm_eq_lem_95 h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.aux_sym_5355.ex, complexExpDef_7]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : auxDef_12653 (Fin g) → auxDef_246 (Fin g) 4 → R,
      (∀ a b, auxDef_12635 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        auxDef_12635 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (auxDef_2073 (auxDef_8180 b) (4 • a)) * ϑ (4 • a + auxDef_8180 b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [auxDef_12635, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := AuxNs3220.eq_of_number_field_lem_11 X fx u
  simp only [v]
  refine (AuxNs3220.aux_ne_zero_lem_267 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using AuxNs3220.aux_ne_zero_lem_506 k s' a)
    (by simpa only [v] using AuxNs3220.aux_ne_zero_lem_506 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : intermediateFieldDef_80} [NumberField L] {e : auxDef_6726 →+* ℂ} {E : ℚ →
    auxDef_6726} {g p : ℕ} (X : MatrixRingHomComplexStruct2 L e E (Fin g)) [Fact p.Prime]
  {ε : auxDef_6726 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_step_43086 : 8 ∣ r)
include t r₀ h_step_43086

theorem aux_lem_15885 (u : AuxNs3220.ringHomPrimeNormDef ε fun b : auxDef_246 (Fin g) r =>
    X.θ (auxDef_8180 b)) {τ} (f : ringHomPrimeNormDef_2 ε 1 τ.1)
    (fx : auxDef_13098 X.Φ τ 32) {N} (n : ¬ p ∣ N) : auxDef_13098 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := aux_lem_27838 X t r₀ h_step_43086 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (AuxNs3220.aux_eq_lem_1000 h (AuxNs3220.aux_ne_zero_lem_1116 t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem aux_lem_15298 (u : ∀ τ : auxDef_8156 L, ringHomPrimeNormDef_2 ε 1 τ.1 → ∀ j,
    auxDef_13098 X.Φ τ (2 ^ j)) :
    AuxNs3220.ringHomPrimeNormDef ε fun b : auxDef_246 (Fin g) r => X.θ (auxDef_8180 b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    norm_ne_zero_of_ring_hom_prime_lem X.aux_sym_7835 X.aux_sym_5355 (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (auxDef_8180 c)).2
  obtain ⟨d, hd⟩ := aux_mem_lem_1571 r₀ (c := auxDef_8180 c + b) (by
    rw [smul_add]
    exact add_mem (aux_mem_lem_1873 r₀ c) (aux_mem_lem_365
      (.trans (by decide) h_step_43086) hb))
  have := (AuxNs3220.of_ring_hom_complex_lem_39 X.aux_sym_5355).aux_sym_2332.aux_sym_5201 (auxDef_8180 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    AuxNs3220.norm_eq_lem_95 (AuxNs3220.of_ring_hom_complex_lem_39 X.aux_sym_5355), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (aux_mem_lem_365 (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end AuxNs4304

end
