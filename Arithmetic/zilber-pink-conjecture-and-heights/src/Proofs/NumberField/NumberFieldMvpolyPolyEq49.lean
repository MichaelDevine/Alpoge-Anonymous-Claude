import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly150
import Proofs.General.AuxLemmas1497
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace AuxNs5875.H.NumberFieldMvpolyNs20
open MvPolynomial aux_sym_4729.K aux_sym_4729.K.P aux_sym_4729.AuxNs924
open aux_sym_4729 (aux_sym_6058 A aux_sym_7604 aux_sym_1701 AuxNs30 AuxNs165 aux_decl_368 auxDef_12410)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
open Fintype (card)
attribute [local irreducible] aux_sym_3620.E
variable {R : ℕ}
theorem aux_sym_7019 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem aux_sym_998 (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] aux_sym_4729.A
theorem aux_lem_7498 {n : ℕ} (h : 0 < n) : aux_sym_1701 n (aux_sym_9078.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, aux_sym_9078.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem of_complex_lem_205 (al : aux_sym_4729.AuxNs4685.intermediateFieldFinrankComplexDef_5) (b : aux_sym_6058 R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : AuxNs893.aux_sym_6599 x R R) (i : ι) : aux_sym_1701 (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have aux_sym_7098 : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := aux_le_lem_3231 b _
  have aux_sym_1247 : 3 ^ (R * R) ≤ A 1 R := aux_le_lem_3231 b _
  have a := al (A 1 R) k (s * x i) (b.trans (aux_le_lem_2368 1 R)) inferInstance (d.trans (aux_le_lem_2368 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((aux_sym_6671.aux_sym_2639.aux_sym_1633.norm_le_lem_301 (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : aux_sym_6058 (A 3 (A 1 R)) := b.trans ((aux_le_lem_2368 1 R).trans (aux_le_lem_2368 3 _))
  have c : aux_sym_1701 (A 3 (A 1 R)) ((s : ℤ) : ℂ) := aux_lem_17504 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (aux_sym_7098.trans (aux_sym_1247.trans (aux_le_lem_2368 3 _)))) (aux_sym_105 b')
  have := aux_sym_8505 (aux_lem_24486 (aux_lem_4805 c) a (aux_sym_105 b')) (aux_le_lem_5047 b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), aux_sym_7019, aux_sym_7019] at this
theorem aux_lem_23168 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : aux_sym_4958 P D (2 ^ D)) : AuxNs30 (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((aux_sym_9078.aux_sym_3096.aux_sym_2249.aux_decl_233 σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact aux_lem_17504 (c := P.coeff m) (by exact_mod_cast (aux_sym_9078.aux_sym_3096.aux_sym_2249.aux_decl_233 σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem aux_sym_9445 {s : aux_sym_4729.K.Sc} {α σ : Type} [AuxNs165 ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : aux_sym_3623 ℂ s f i] [aux_sym_2733 s (card σ) k] [aux_sym_2733 s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, aux_sym_4958 P D (2 ^ D)) :
    aux_sym_7622 auxDef_12410 s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨h.p.c⟩
  refine ⟨aux_sym_5 s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : aux_sym_7622 auxDef_12410 s _ (max i (max j k) + 20) := (aux_sym_7622.rel (T := auxDef_12410) (h := aux_sym_360.aux_sym_1783 (s := s) (aux_lem_23168 (g P m)) α f i) (g := fun _ => 0)).up
  exact (AuxNs893.P.eval_eq_lem_112 _ _).symm.trans (q.h _ _ _ _ e ((AuxNs893.P.eval_eq_lem_112 _ _).trans (u P m)))
theorem aux_sym_7769 {κ μ : Type} [Fintype κ] [Fintype μ] (b : aux_sym_6058 R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : aux_sym_1701 R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, aux_sym_1701 R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, aux_sym_4958 f D (2 ^ D)) (g : ∀ f ∈ 𝒢, aux_sym_4958 f D' (2 ^ D')) (N : Set κ) : aux_sym_7604 (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : aux_sym_2733 (aux_sym_4813 b) (card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) (card μ) 0 := ⟨m⟩
  have : aux_sym_2733 (aux_sym_4813 b) D 0 := ⟨d⟩
  have : aux_sym_2733 (aux_sym_4813 b) D' 0 := ⟨d'⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 b) ζ 0 := ⟨fun _ => a⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, aux_sym_3623 ℂ (aux_sym_4813 b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨aux_sym_5 _ _ _, aux_sym_68 _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨aux_sym_5 _ _ _, aux_sym_68 _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := aux_sym_9445 (s := aux_sym_4813 b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := aux_sym_3623.aux_decl_151 (h := p)) e
  have h2 := aux_sym_9445 (s := aux_sym_4813 b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : aux_sym_7622 auxDef_12410 (aux_sym_4813 b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨aux_sym_5 _ _ _, aux_sym_10488 _ _⟩
  exact aux_lem_3209 b (h := aux_sym_7622.ex (h := aux_sym_7622.aux_decl_400 (h := h1) (h' := aux_sym_7622.aux_decl_400 (h := h2) (h' := h3))))
theorem aux_lem_25493 {g r M : ℕ} {𝒯} {x y : aux_sym_2832.aux_sym_3063 g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : aux_sym_2832.aux_sym_10349 𝒯 x) : aux_sym_2832.aux_sym_10349 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem aux_sym_281 (aux_sym_9404 : aux_sym_2832.aux_sym_7922) (aux_sym_7426 : AuxNs893.auxDef_9242) (eq : AuxNs893.mvpolyComplexFinsetDef_9) (ht : AuxNs893.mvpolyComplexDef_21) (al : aux_sym_4729.AuxNs4685.intermediateFieldFinrankComplexDef_5) : auxDef_7877 := fun g M lv r R aux_sym_8806 𝔥 T ad sz => by
  have aux_sym_6523 : AuxNs893.AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have b : aux_sym_6058 R := ((AuxNs893.AuxNs34.aux_sym_7269 g).E 8).mono (lv.le.trans m1)
  have aux_sym_3389 : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, aux_sym_3620.E k R ≤ A 1 R := fun k l => (aux_le_lem_10503 (by omega) (by omega)).trans_eq (by unfold aux_sym_4729.A; rfl)
  have l1 : A 1 R ≤ A 6 R := aux_le_lem_6523 (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R aux_sym_8806 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (aux_sym_9404 g r M _ _ (aux_sym_7426 g M aux_sym_6523).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, aux_sym_1323, aux_sym_1492⟩ := eq g M aux_sym_6523 r R aux_sym_8806 (none, c)
  have : aux_sym_2733 (aux_sym_4813 b) M 0 := ⟨m1⟩
  have : aux_sym_2733 (aux_sym_4813 b) g 0 := ⟨le_of_add_le_left aux_sym_8806.2⟩
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨le_of_add_le_right aux_sym_8806.2⟩
  have n1 : card (aux_sym_2832.aux_sym_3063 g r M) ≤ A 1 R := aux_le_lem_3231 b _
  have aux_sym_6544 : 8 * M ^ 2 ≤ A 1 R := aux_le_lem_3231 b _
  have a : aux_sym_1701 (A 6 R) (aux_sym_2832.aux_sym_7288.aux_sym_9820 M) := by
    have := aux_sym_8505 (aux_lem_7498 (n := 8 * M ^ 2) (by have := lv.1; positivity)) (aux_sym_6544.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * aux_sym_2832.co M T' (none, c))⁻¹ • s • aux_sym_2832.co M T' = aux_sym_9078.F.aux_sym_138 (aux_sym_2832.co M) (none, c) T' := funext fun k => by
    simp only [aux_sym_9078.F.aux_sym_138, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_7769 (b.trans (aux_le_lem_2368 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => aux_sym_8505 (of_complex_lem_205 al (b.trans (aux_sym_3620.aux_le_lem_6896 180 R)) ar i) ((aux_sym_998 5 (e1 _ (by norm_num))).trans_eq (aux_sym_7019 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (aux_sym_1323 f m).1) (fun f m => (pr f m).1)
    {k | aux_sym_2832.co M T' k ≠ 0} _ _ _ _ (aux_sym_3812 e ((aux_sym_7019 1 6 R).trans_le (aux_le_lem_6523 (by norm_num) R)))
    ⟨(s * aux_sym_2832.co M T' (none, c))⁻¹, fun f m => w ▸ (aux_sym_1323 f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (AuxNs893.P.aeval_iff_of_mvpoly_complex_lem_2 ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := aux_sym_1492 (t • z') u1 (aux_lem_25493 aux_sym_10939 o)
  have t0 := left_ne_zero_of_mul (aux_sym_10939 _ c0)
  have pa : aux_sym_5591 (aux_sym_2832.co M T'') z' := ⟨t⁻¹ * (aux_sym_2832.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (aux_sym_2832.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (AuxNs893.P.aeval_iff_of_mvpoly_complex_lem_2 ρ h pa).1 (aux_sym_8753 f m)⟩, pa⟩
end AuxNs5875.H.NumberFieldMvpolyNs20
