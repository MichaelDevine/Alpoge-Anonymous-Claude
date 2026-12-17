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
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixMod15
import Proofs.Matrix.MatrixLinearMapComplexNeZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

def aux_sym_6987 {n : Type} (k : ℤ) : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem of_complex_lem_853 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem prod_of_complex_lem_3 {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine of_complex_lem_853 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem sum_of_matrix_complex_lem_4 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (k : ℤ) (b : aux_sym_6119 (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b)))) := by
  obtain ⟨c, c₀, hc⟩ := sum_le_of_matrix_lem h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (exp_sum_lem_2.mul_left _) fun l => complex_norm_le_of_matrix_lem_8 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := aux_sym_5201 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine of_complex_lem_853 (s.hasSum.mul_left (ex (aux_sym_822 (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))).1 ⬝ᵥ aux_sym_5201 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376]
  congr 1
  have e₁ : aux_sym_822 (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [aux_sym_822, aux_sym_152, aux_sym_9366, aux_sym_6987, div_eq_inv_mul, mul_assoc]
  have e₂ : aux_sym_822 (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [aux_sym_822, aux_sym_152, aux_sym_9366, aux_sym_6987, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [aux_sym_5201, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    eq_of_complex_lem_972 h.1 u w, two_smul]
  field_simp
  ring

theorem sum_prod_of_matrix_lem {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (k : ℤ) (m : Fin l → aux_sym_6119 (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 (m j))))) := by
  refine of_complex_lem_853 ((prod_of_complex_lem_3 fun j => sum_of_matrix_complex_lem_4 z h k (m j)).tsum_fiberwise (aux_decl_156 m)) fun M => ?_
  have e : aux_decl_156 m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | aux_decl_156 m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, aux_decl_156 m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => aux_decl_156 m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (ne_zero_of_complex_lem_37 _), ih]
  · congr 2
    simp only [aux_decl_156, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem of_matrix_complex_lem_69 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    AuxNs2290 (ex (k / r ^ 2)) D ⊤ fun b : aux_sym_6119 (Fin g) r => aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (sum_prod_of_matrix_lem z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_mem_lem_1468 (z : r ≠ 0) {a : aux_sym_9092 (Fin g)} (h : r • a ∈ AuxStruct291 _) :
    ∃ b : aux_sym_6119 (Fin g) r, a - aux_sym_9366 b ∈ AuxStruct291 _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := AuxNs4764.aux_iff_lem_550.1 h
  obtain ⟨b, hb⟩ := aux_sym_6445.aux_sym_27 (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show aux_sym_6445.up (0 : aux_sym_6119 (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, AuxNs4764.aux_iff_lem_550.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', aux_sym_6445.up] at this
    simp only [aux_sym_9366, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', aux_sym_6445.up] at this
    simp only [aux_sym_9366, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem aux_mem_lem_1905 (z : r ≠ 0) (b : aux_sym_6119 (Fin g) r) : r • aux_sym_9366 b ∈ AuxStruct291 _ := by
  have aux_sym_6612 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine AuxNs4764.aux_iff_lem_550.2 ⟨aux_sym_6445.up b, ?_⟩
  ext i <;> simp [aux_sym_9366, aux_sym_6445.up] <;> field_simp

theorem aux_mem_lem_784 {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : aux_sym_9092 (Fin g)} (ha : n • a ∈ AuxStruct291 _) :
    aux_sym_6987 k a - a ∈ AuxStruct291 _ := by
  obtain ⟨l, e⟩ := AuxNs4764.aux_iff_lem_550.1 ha
  refine AuxNs4764.aux_iff_lem_550.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [aux_sym_6987]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [aux_sym_6987, h, ← this]
  ring

theorem aux_mem_lem_2445 (k : ℤ) {a : aux_sym_9092 (Fin g)} (ha : a ∈ AuxStruct291 _) : aux_sym_6987 k a ∈ AuxStruct291 _ := by
  have := add_mem (aux_mem_lem_784 (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem aux_eq_lem_1513 (k : ℤ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 (aux_sym_6987 k a) (aux_sym_6987 k b) = k * aux_sym_4960 a b := by
  simp [aux_sym_4960, aux_sym_6987, mul_sub]

theorem aux_eq_lem_6628 {a b : aux_sym_9092 (Fin g)} {m n : ℕ} (ha : m • a ∈ AuxStruct291 _) (hb : n • b ∈ AuxStruct291 _) :
    ∃ s : ℤ, m * n * aux_sym_4960 a b = s := by
  obtain ⟨s, -, e, -⟩ := AuxNs4764.aux_eq_lem_15078 ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [aux_sym_4960, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem aux_ne_zero_lem_732 (s : aux_sym_4990 Ω) (a : aux_sym_9092 (Fin g)) : ∃ b, 2 • b ∈ AuxStruct291 _ ∧ aux_sym_4578 Ω (aux_sym_152 (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.aux_ne_zero_lem_1108 even_two two_ne_zero ((2 : ℝ)⁻¹ • aux_sym_152 a))
  refine ⟨aux_sym_9366 b, aux_mem_lem_1905 two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • aux_sym_152 a + aux_sym_283 b = aux_sym_152 (a + aux_sym_9366 b) := by
    ext i <;> simp [aux_sym_152, aux_sym_283, aux_sym_9366]
  simp only [AuxNs2092.K.aux_sym_317, aux_sym_79, this, e, mul_zero, Pi.zero_apply]

theorem aux_ne_zero_lem_811 (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    aux_sym_3755 fun b : aux_sym_6119 (Fin g) r => aux_sym_4578 Ω (aux_sym_152 (aux_sym_6987 k (aux_sym_9366 b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, aux_sym_2424⟩ := aux_ne_zero_lem_732 s (aux_sym_6987 k (aux_sym_9366 b))
  obtain ⟨b', e⟩ := aux_mem_lem_1468 z (a := aux_sym_9366 b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (aux_mem_lem_1905 z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => aux_sym_2424 ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (aux_lem_20576 s one_ne_zero).aux_sym_5201 (aux_sym_6987 k (aux_sym_9366 b')) _ (sub_mem (aux_mem_lem_2445 k e) (aux_mem_lem_784 h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end aux_sym_4240.K.aux_sym_2504

end
