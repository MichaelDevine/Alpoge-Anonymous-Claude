import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.MvPolynomial.MvpolyMatrixDetMem14
import Proofs.MvPolynomial.MvpolyMatrixSubmodule56
import Proofs.Matrix.MatrixSubmoduleLinearMapEq48

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs4118
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_3000 aux_sym_6671.aux_sym_9823.aux_sym_10149 MvPolynomial AuxNs924 Pointwise
open AuxNs6498 (aux_sym_360 aux_sym_10430 aux_sym_3395 aux_decl_38 aux_sym_79)
variable {D : AuxStruct54} {F : ℕ → ℕ} {b d : ℕ} {g a : aux_sym_5046 D.n ℚ} {x : aux_sym_3583 D.n ℝ}

open aux_sym_6671.aux_sym_298 aux_sym_6671.H aux_sym_6671.H.AuxNs1875 in
theorem eq_zero_of_subalgebra_complex_lem_2 (bs : auxDef_369) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (al : auxDef_9491) (aux_sym_3939 : aux_sym_6671.F.compactDef_3) (aux_sym_6313 : subalgebraComplexEventuallyDef) (hx : x ∈ D.X) (f : aux_sym_3583 D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ), N.MatrixDetNs5.aux_sym_9621 𝓡 aux_sym_135 → f ∈ 𝓡) (z : ∀ γ ∈ D.aux_sym_5807 3, f (aux_sym_47 γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : aux_sym_3583 D.n ℝ, aux_sym_47 1 x = x := fun x => (congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)
  have n0 : D.aux_sym_5787 ⊤ D.y₀ := ⟨aux_sym_9507.aux_mem_lem_1004, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, aux_sym_2167, k⟩ := aux_sym_6313 D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, aux_sym_10106⟩ := (aux_sym_3939 D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.aux_sym_179 U y := by
    have := Set.image_mono (f := aux_sym_47 γ⁻¹) (show D.X ⊆ _ from fun x m => aux_sym_10106 ⟨m, aux_lem_29828⟩)
    rwa [(aux_sym_9507.aux_lem_7335 (inv_mem hγ)).2, ← aux_sym_10662, inv_mul_cancel, aux_sym_324] at this
  obtain ⟨z₁, aux_sym_7635, e1⟩ := exp_eq_lem_28 aux_sym_5791 t.1 (h7 hx)
  obtain ⟨z₂, aux_sym_4725, e2⟩ := exp_eq_lem_28 aux_sym_5791 t.1 (h7 hy')
  have := k f (hF 𝓡 aux_sym_2167) _ (k f (hF 𝓡 aux_sym_2167) x (fun γ m => z γ (le m)) y hy _ (neg_mem aux_sym_7635)) y hy _ aux_sym_4725 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, aux_eq_lem_14178, mulVec_mulVec y, mul_eq_one_comm.1 (aux_eq_lem_7269 _), one_mulVec, ← e2] at this
theorem aux_sym_5762 {n : ℕ} (h : 1 ≤ b) : aux_sym_4990 b (1 : aux_sym_5527 n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem aux_le_lem_2324 {n : ℕ} {A B : aux_sym_5046 n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem aux_mem_lem_989 (j : ℕ) : ∀ γ ∈ {γ ∈ D.aux_sym_5807 3 | aux_sym_4990 b γ} ^ j, γ ∈ D.aux_sym_5807 3 ∧ aux_sym_4990 ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, aux_sym_5762 le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(aux_le_lem_2324 (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (aux_le_lem_2324 (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem aux_eq_lem_8134 (γ : aux_sym_5527 D.n) (y) : aux_sym_135 (aux_sym_47 γ y) = aux_decl_38 (aux_sym_3395 γ.1) *ᵥ aux_sym_135 y := by rw [← aux_eq_lem_14840, aux_eq_lem_2452]
theorem complex_card_le_of_subalgebra_lem (pd : ∀ f : aux_sym_3583 D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ), N.MatrixDetNs5.aux_sym_9621 𝓡 aux_sym_135 → f ∈ 𝓡) → (∀ γ ∈ D.aux_sym_5807 3, f (aux_sym_47 γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : subgroupDef_26 D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → aux_sym_5527 D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.aux_sym_5807 3 ∧ aux_sym_4990 ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (aux_sym_135 (aux_sym_47 (γ j) x)) = ν k (aux_sym_135 y) := by
  classical
  have ch := aux_decl_49 (fun γ : aux_sym_5527 D.n => ν k (aux_sym_135 (aux_sym_47 γ x))) (fun γ => (linear_map_complex_eq_of_matrix_lem_2 (aux_decl_38 (aux_sym_3395 γ.1))).imp fun ρ e β => by
    rw [← e, ← aux_eq_lem_8134, Q.aux_sym_10662]) (S := {γ ∈ D.aux_sym_5807 3 | aux_sym_4990 b γ}) ⟨one_mem _, aux_sym_5762 o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := exists_linearIndependent ℂ ((fun γ : aux_sym_5527 D.n => ν k (aux_sym_135 (aux_sym_47 γ x))) '' ({γ ∈ D.aux_sym_5807 3 | aux_sym_4990 b γ} ^ ((D.n + 1) ^ k + 1)))
  have := aux_sym_7098.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, aux_sym_7098.fintype_card_le_finrank.trans_eq fr, fun j => aux_mem_lem_989 _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (aux_sym_135 y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (aux_sym_135 y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (aux_sym_135 y))]
  simp [ν, mul_comm]
def AuxNs51 {n : ℕ} (L : MatrixSumStruct n) {A : Type} [CommRing A] (t i : A) (ξ : aux_sym_3583 n A) : aux_sym_5046 n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def aux_sym_4818 {n : ℕ} {A : Type} [CommRing A] (P P' : aux_sym_5046 n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem of_mvpoly_complex_lem_50 {ι : Type} {ξ : aux_sym_3583 D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ AuxNs382 ι ^ 1) : aux_sym_3340 1 (ad D.L _ ξ) := fun i j => by
  rw [aux_sym_6671.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem eval_eq_of_complex_lem_17 (P : aux_sym_5046 D.n ℂ) : ∃ Q ∈ AuxNs382 (Fin D.n) ^ (2 * D.n), ∀ y, eval (aux_sym_135 y) Q = aux_sym_4818 P (D.pm y) := by
  have u : aux_sym_3340 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := of_mvpoly_complex_lem_50 aux_mem_lem_1690
  have v : aux_sym_3340 2 (AuxNs51 D.L (C 2⁻¹) (C Complex.I) X) := (((u.aux_sym_10448 _).up (by decide)).aux_sym_60 (by rw [pow_two]; exact u.mul u)).aux_sym_10448 _
  refine ⟨aux_sym_4818 (P.map C) (AuxNs51 D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, aux_sym_4818] using (((aux_sym_3340.c (k := 0) P).mul v).add ((aux_sym_3340.aux_sym_62.aux_sym_60 (aux_sym_3340.c (k := 0) P)).mul (aux_sym_3340.aux_sym_62.aux_sym_60 v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : aux_sym_5046 D.n (MvPolynomial (Fin D.n) ℂ)), (eval (aux_sym_135 y)).mapMatrix (t • Y) = eval (aux_sym_135 y) t • (eval (aux_sym_135 y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (aux_sym_135 y)) t (Y i j)
  simp only [aux_sym_4818, AuxNs51, (eval (aux_sym_135 y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, aux_sym_9823.aux_sym_10149.aux_eq_lem_10227, show (P.map C).map (eval (aux_sym_135 y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (aux_sym_135 y) ∘ X = aux_sym_135 y from funext eval_X]
  rfl
theorem aux_eq_lem_16074 (h : aux_sym_10430 D D d g) (y) : aux_decl_38 g * D.pm y = D.pm (aux_sym_79 g y) * aux_decl_38 g := by
  have := aux_lem_11211 h (aux_sym_135 y)
  rw [AuxStruct54.pm, AuxStruct54.pm, AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, aux_eq_lem_2452, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem aux_lem_13434 (h : aux_sym_10430 D D d g) (k : aux_sym_10430 D D b a) (y) : (aux_decl_38 g).det * (D.pm y * aux_decl_38 g⁻¹ * aux_decl_38 a * D.pm y +
    (1 - D.pm y) * aux_decl_38 g⁻¹ * aux_decl_38 a * (1 - D.pm y)).det = aux_sym_4818 (D.pm (aux_sym_79 g y)) (D.pm (aux_sym_79 a y)) * (aux_decl_38 a).det := by
  rw [aux_sym_4818, ← det_mul, ← det_mul]
  congr 1
  have u : aux_decl_38 g * D.pm y * aux_decl_38 g⁻¹ = D.pm (aux_sym_79 g y) := by rw [aux_eq_lem_16074 h, mul_assoc, aux_eq_lem_4216 h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, aux_eq_lem_4216 h, aux_eq_lem_16074 k]
  simp only [mul_assoc, aux_eq_lem_16074 k]
theorem of_subring_complex_lem_9 {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : aux_sym_5750 S (aux_sym_135 x)) : AuxNs133 S (D.pm x) :=
  (((AuxNs133.ad h).smul i).aux_sym_60 (pow_two (D.aux_sym_905 x) ▸ (AuxNs133.ad h).mul (AuxNs133.ad h))).smul t
theorem aux_lem_19932 {R : ℕ} (h : auxDef_6426 ℝ R x) (i) : aux_sym_1701 R (aux_sym_135 x i) := K.P.aux_sym_2284 Complex.ofRealHom (h (i, ()))
theorem aux_decl_164 (bs : auxDef_369) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (al : auxDef_9491) (aux_sym_3939 : aux_sym_6671.F.compactDef_3) (aux_sym_6313 : H.AuxNs1875.subalgebraComplexEventuallyDef) (fl : K.complexDef_177) (aux_sym_8744 : AuxStruct114 F) (aux_sym_3555 : auxDef_12687 F) : auxDef_8050 (aux_sym_8270 F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : aux_sym_6058 (F R) := h.1.1.trans (aux_sym_8744.aux_sym_3 R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (aux_sym_8744.aux_sym_3 R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := complex_card_le_of_subalgebra_lem (eq_zero_of_subalgebra_complex_lem_2 bs aux_sym_5791 al aux_sym_3939 aux_sym_6313 m) ((aux_sym_3555 D R h.1).2.2 3 three_pos (K.P.aux_sym_105 h.1.1)) (K.P.aux_sym_105 B) (2 * D.n)
  have aux_sym_6544 : 2 * D.n ≤ A 1 (F R) := AuxNs4961.aux_sym_255 (j := 0) B (K.P.aux_sym_105 B) n
  have aux_sym_1186 : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := AuxNs4961.aux_sym_9569 B (AuxNs4961.ad (j := 0) B n (K.P.aux_sym_105 B)) aux_sym_6544
  have aux_sym_9071 : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    AuxNs4961.aux_sym_9569 B (AuxNs4961.up (AuxNs4961.ad B (AuxNs4961.aux_sym_255 (j := 0) B n le_rfl) (AuxNs4961.aux_sym_2745 B (by decide)))) (AuxNs4961.ad B aux_sym_1186 (AuxNs4961.aux_sym_2745 B (by decide)))
  have q : ∀ j, AuxNs4330 (A 4 (F R)) (aux_sym_3395 (γ j).1) := fun j i l => aux_lem_17504 (((s j).2 i l).1.trans (Nat.cast_le.2 aux_sym_9071)) (AuxNs4961.aux_sym_2745 B (by decide))
  have st : ∀ j {z : ℂ}, aux_sym_1701 (aux_sym_9569^[4] (A j (F R))) z → aux_sym_1701 (A (1 + j) (F R)) z := fun j z t => aux_sym_8505 t ((aux_le_lem_5047 (AuxNs4961.aux_sym_7269 B)).trans AuxNs4961.aux_eq_lem_6854.le)
  have h_step_31393 : ∀ j i, aux_sym_1701 (A 6 (F R)) (aux_sym_135 (aux_sym_47 (γ j) c) i) := fun j i => by
    rw [aux_eq_lem_8134]
    exact st 5 (sum_mem_of_card_lem_2 (s := Finset.univ) (f := fun l => aux_decl_38 (aux_sym_3395 (γ j).1) i l * aux_sym_135 c l) (by simpa using AuxNs4961.aux_sym_151 n) fun l _ =>
    st 4 (aux_lem_24486 (aux_lem_24355 (q j i l)) (aux_sym_8505 (aux_lem_19932 h.2.2.1 l) (AuxNs4961.aux_sym_151 (aux_sym_8744.aux_sym_3 R))) (AuxNs4961.aux_sym_2745 B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (aux_sym_135 (aux_sym_47 (γ j) c)) f)) (AuxNs4961.aux_sym_7269 B) (by simp) (AuxNs4961.up (cd.trans aux_sym_1186))
    fun f j => mvpoly_lem_295 (st 6 (prod_lem_103 (by simpa using AuxNs4961.up aux_sym_6544) fun i _ => by
      cases f i; exacts [by simpa using M.aux_lem_15005 (K := ℂ) (AuxNs4961.aux_sym_7269 B) (c := 1) le_rfl, h_step_31393 j _]))
  rw [AuxNs4961.aux_eq_lem_6854] at this
  have le := (aux_sym_8744.aux_sym_3 R).trans (AuxNs4961.aux_le_lem_6760 (j := 0) aux_sym_8744 (by decide))
  refine ⟨Finset.univ.image fun j => aux_sym_3395 (γ j).1, Finset.card_image_le.trans ((cd.trans aux_sym_1186).trans (AuxNs4961.aux_le_lem_6760 aux_sym_8744 (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨aux_lem_33514 (q j) (AuxNs4961.aux_le_lem_6760 aux_sym_8744 (by decide)), 1, aux_sym_9823.aux_sym_6640 (s j).1⟩
  have aux_sym_7007 := fun {z : ℂ} (t : aux_sym_1701 R z) => aux_mem_lem_463 t p hp (le.trans_lt l) V w
  have aux_sym_7635 := fun {d g} (o : Nat.Coprime d p) (k : aux_sym_10430 D D d g) => (of_prime_coprime_lem_5 (v := ⟨V, w⟩) hp o k).le aux_le_lem_4959
  have aux_sym_4725 : ∀ {d g}, Nat.Coprime d p → aux_sym_10430 D D d g → aux_sym_5750 V.toSubring (aux_sym_135 (aux_sym_79 g c)) := fun o k =>
    (aux_eq_lem_2452 _ c).symm ▸ (aux_sym_7635 o k).aux_sym_317 fun i => aux_sym_7007 (aux_lem_19932 h.2.2.1 i)
  have aux_sym_5959 := fun {x : aux_sym_3583 D.n ℝ} => of_subring_complex_lem_9 (x := x) (S := V.toSubring) (aux_sym_7007 (K.P.aux_lem_32291 h.1.1 16 le_rfl (by norm_num)))
    (aux_sym_7007 (K.P.aux_lem_32291 h.1.1 1 (by decide) (by simp)))
  have aux_sym_6145 := aux_sym_5959 fun i => aux_sym_7007 (aux_lem_19932 h.2.2.1 i)
  have y : aux_sym_79 g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have aux_sym_3836 : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (aux_sym_135 (aux_sym_47 (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (aux_sym_135 (aux_sym_47 (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (aux_sym_135 (aux_sym_47 (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (aux_sym_135 (aux_sym_79 g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((AuxNs4961.aux_le_lem_6760 aux_sym_8744 (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((aux_sym_3836 _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, aux_sym_4725 o k _])
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := eval_eq_of_complex_lem_17 (D.pm (aux_sym_79 g c))
  have u := eval_sum_eq_of_mvpoly_lem_2 aux_sym_1323 fun f => (e' f).symm.trans ((aux_sym_3836 _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (aux_sym_3836 t' f)))
  simp only [aux_sym_1492] at u
  rw [aux_sym_4818, show D.pm (aux_sym_79 g c) * D.pm (aux_sym_79 g c) + (1 - D.pm (aux_sym_79 g c)) * (1 - D.pm (aux_sym_79 g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (aux_eq_lem_16336 y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => AuxNs64.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : aux_sym_10430 D D 1 (aux_sym_3395 (γ j).1) := aux_sym_9823.aux_sym_6640 (s j).1
  have r1 := aux_sym_7635 p.coprime_one_left r
  have r2 := (aux_sym_9823.aux_lem_9223 r1.det (aux_sym_7635 p.coprime_one_left (aux_lem_33225 r)).det (by rw [← det_mul, aux_eq_lem_4216 r, det_one, map_one])).1
  rw [← aux_sym_9823.aux_eq_lem_12579 r2, mul_comm, ← aux_eq_lem_14840, ← aux_lem_13434 k r]
  exact aux_sym_9823.aux_sym_6681 (aux_sym_7635 o k).det (AuxNs64.P.aux_sym_9905 ((((aux_sym_6145.mul (aux_sym_7635 o (aux_lem_33225 k))).mul r1).mul aux_sym_6145).add ((((AuxNs133.aux_sym_62.aux_sym_60 aux_sym_6145).mul (aux_sym_7635 o (aux_lem_33225 k))).mul r1).mul
    (AuxNs133.aux_sym_62.aux_sym_60 aux_sym_6145))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end aux_sym_4729.M.AuxNs4118
