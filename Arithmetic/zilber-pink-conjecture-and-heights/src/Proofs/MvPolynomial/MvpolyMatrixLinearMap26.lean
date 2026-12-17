import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.MvPolynomial.MvpolyMatrixLinearMap27
import Proofs.Matrix.MatrixFinsetCardIff2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_2591 AuxNs1671.aux_sym_1764 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_2832 (aux_sym_9323 aux_sym_267)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {χ χ' : aux_sym_3583 n ℚ} {φ φ' : aux_sym_3583 n ℂ → ℂ} {Γ : Subgroup (aux_sym_5527 n)}

theorem aux_lem_14664 {δ V} (h : V ⊆ aux_sym_94 D μ₀) (k : ∀ μ ∈ aux_sym_94 D μ₀, μ ∉ V → ∃ F ∈ complexFinsetSumDef_3 D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    AuxNs200 D μ₀ Γ δ V := ⟨{F ∈ complexFinsetSumDef_3 D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure AuxNs1378 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (χ : aux_sym_3583 n ℚ) (φ : aux_sym_3583 n ℂ → ℂ) : Prop where
  ho : ∃ f : aux_sym_2504 D μ₀ → ℂ, ∀ μ F, AuxNs564 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  aux_sym_9982 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ aux_sym_94 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * φ μ
theorem AuxNs1378.mul (h : AuxNs1378 D μ₀ χ φ) (h' : AuxNs1378 D μ₀ χ' φ') : AuxNs1378 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.aux_sym_9982 s a μ m, h'.aux_sym_9982 s a μ m, show aux_decl_221 ℂ (χ + χ') = aux_decl_221 ℂ χ + aux_decl_221 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        aux_sym_2832.aux_sym_2758, aux_sym_2832.aux_sym_2758, aux_sym_2832.aux_sym_2758, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def aux_sym_7169 (w i : ℕ) (χ : aux_sym_3583 n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem aux_sym_2439 (w i : ℕ) : aux_sym_7169 w i (0 : aux_sym_3583 n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem aux_sym_1386 {w : ℕ} (h : ∀ k, aux_sym_4729.aux_sym_4554 w (χ k)) : aux_sym_7169 w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := aux_sym_4729.B.aux_iff_lem_1300.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : aux_sym_3583 n ℂ → κ → ℂ) (v : aux_sym_3583 n ℂ → κ' → ℂ) (w : ℕ)
structure aux_sym_2464 (i j : ℕ) (χ : aux_sym_3583 n ℚ) (φ : aux_sym_3583 n ℂ → ℂ) : Prop where
  aux_sym_6347 : AuxNs1378 D μ₀ χ φ
  ht : aux_sym_7169 w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  aux_sym_2926 : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem aux_sym_2464.c (c : ℂ) : aux_sym_2464 D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(AuxStruct77.c c).ho, (AuxStruct77.c c).aux_sym_9982⟩, aux_sym_2439 w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem aux_sym_2464.mul (h : aux_sym_2464 D μ₀ u v w i j χ φ) (h' : aux_sym_2464 D μ₀ u v w i' j' χ' φ') :
    aux_sym_2464 D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.aux_sym_2926
  obtain ⟨C', p', b'⟩ := h'.aux_sym_2926
  refine ⟨h.aux_sym_6347.mul h'.aux_sym_6347, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem aux_sym_2464.pow (h : aux_sym_2464 D μ₀ u v w i j χ φ) (k : ℕ) : aux_sym_2464 D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using aux_sym_2464.c 1
  | succ k aux_sym_10199 => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using aux_sym_10199.mul h
theorem aux_sym_2464.aux_sym_39 (q : aux_sym_7169 w i χ) (t : Finset ι) {φ : ι → aux_sym_3583 n ℂ → ℂ} (h : ∀ x ∈ t, aux_sym_2464 D μ₀ u v w i j χ (φ x)) :
    aux_sym_2464 D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (aux_sym_2464 D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.aux_sym_6347.ho.elim fun f p => h'.aux_sym_6347.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.aux_sym_6347.aux_sym_9982 s a μ m, h'.aux_sym_6347.aux_sym_9982 s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.aux_sym_2926.elim fun C b => h'.aux_sym_2926.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(AuxStruct77.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → aux_sym_3583 n ℚ} {φ : ι → aux_sym_3583 n ℂ → ℂ} (h : ∀ x, aux_sym_2464 D μ₀ u v w i j (χ x) (φ x))
include h
theorem aux_sym_2464.aux_sym_176 (β : ι → ℕ) (t : Finset ι) :
    aux_sym_2464 D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using aux_sym_2464.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem aux_sym_2464.aux_sym_8752 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : aux_sym_2464 D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (aux_sym_2464.c _).mul (aux_sym_2464.aux_sym_176 h β β.support)
theorem aux_sym_2464.aux_sym_347 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : aux_sym_2464 D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (aux_sym_3583 n ℚ)) (ψ : aux_sym_3583 n ℚ → aux_sym_3583 n ℂ → ℂ), (∀ c ∈ s, aux_sym_2464 D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .aux_sym_39 ((aux_sym_2464.aux_sym_8752 h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (aux_sym_2464 D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((aux_sym_2464.aux_sym_8752 h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem aux_sym_5113 {k f} (h : AuxNs2025 D μ₀ Γ k χ f) : AuxNs2025 D.aux_decl_417 μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem complex_analytic_of_mvpoly_lem_16 {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => aux_sym_8367 s (of F)) F := by
  simpa only [aux_sym_8367, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem aux_sym_10582 {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
include a aux_sym_1524 h₀
include x in
theorem aux_lem_23564 {θ} (h : B.D.aux_sym_8435 θ) : AuxNs1378 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.aux_lem_9062 B.D).2.1 θ h).2.1
  refine ⟨aux_sym_5811 (fun k => (aux_lem_14639 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (aux_sym_283 e m).2.1, rfl⟩, (q _ (aux_sym_283 e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ m ((G D ℂ 2).neg_mem h)).1, complex_eq_lem_158, one_mul]
end AuxNs5875.AuxNs399
