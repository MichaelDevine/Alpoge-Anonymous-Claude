import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixComplexCard
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixTraceSubmoduleEq20

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs4604
open aux_sym_6671 Matrix Finset MvPolynomial aux_sym_4729.AuxNs924
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
open aux_sym_6671.LT.M (AuxStruct41 Q eq_of_matrix_ring_hom_lem_33 aux_sym_5461)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem aux_lem_29793 (f : A →+* A') {P : MvPolynomial σ A} (h : AuxNs30 R P) : AuxNs30 R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ aux_sym_2284 f (h.2 w)⟩
theorem aux_lem_23168 (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : AuxNs30 R (map f P)) : AuxNs30 R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => aux_sym_7484 f i (coeff_map f P w ▸ h.2 w)⟩
def AuxNs51 (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, AuxNs30 R (M i j)
theorem aux_sym_1539 (s : aux_sym_5908) {M : Matrix τ υ ℂ} (h : aux_sym_10453 R M) : aux_sym_10453 R (M.map s) := fun i j => aux_sym_2284 s.toRingHom (h i j)
theorem aux_lem_24120 [DecidableEq ι] (b : aux_sym_6058 R) {v : ι → A} (h : aux_sym_8288 R v) : aux_sym_10453 R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, aux_sym_738 (aux_sym_6691 b)]
theorem aux_lem_19261 (b : aux_sym_6058 R) : aux_sym_1701 R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (aux_sym_6691 b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (aux_sym_6691 b (k := 2))), by simp⟩
theorem aux_lem_30963 {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : AuxStruct114 F) (b₀ : aux_sym_6058 R)
include g₀ b₀
theorem aux_le_lem_4786 {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (AuxNs4961.aux_sym_255 b₀ (j := 0) p q).trans (aux_sym_5572 g₀ R)
theorem aux_lem_30822 [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : AuxNs51 R M) (v : AuxNs51 R N) : AuxNs51 (F R) (M * N) := fun i j =>
  aux_sym_2248 (sum_of_card_lem_2 (c.trans (aux_sym_2349 8 R)) fun k _ => aux_lem_8308 d (u i k) (v k j) (aux_sym_6691 b₀)) (aux_le_lem_6280 g₀ b₀ (k := 12))
theorem aux_lem_27073 {M N : Matrix τ υ A} (u : aux_sym_10453 R M) (v : aux_sym_10453 R N) : aux_sym_10453 (F R) (M - N) := fun i j => aux_lem_21782 g₀ b₀ (u i j) (v i j)
theorem of_complex_lem_82 {x : ℂ} (h : aux_sym_1701 R x) {k : ℤ} (l : |k| ≤ R) : aux_sym_1701 (F R) (x ^ k) := by
  have p : aux_sym_1701 (F R) (x ^ k.natAbs) := by
    simpa using prod_mem_of_finset_lem_21 g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact aux_lem_4805 p
variable (ln : aux_sym_556 F)
include ln
theorem aux_sym_1952 [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : aux_sym_10453 R M) (v : aux_sym_8288 R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : aux_sym_8288 (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem of_matrix_linear_map_lem_2 [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, aux_sym_10453 R (T (Pi.single j 1))) → aux_sym_10453 R (T x) → T y = 0) → y = 0) : aux_sym_8288 (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, aux_sym_1701 R (l (Pi.single j 1))) ∧ aux_sym_1701 R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact aux_sym_1952 g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem aux_sym_7793 {L : MatrixSumStruct n} (s : aux_sym_9112 R L) {ρ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (aux_sym_3583 n ℂ), (∀ u, aux_sym_8288 R u → aux_sym_10453 R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    aux_sym_10453 (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have aux_sym_10513 : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have aux_sym_4713 : ∀ a j v, aux_sym_8288 (F^[a] R) v → aux_sym_10453 (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    sum_mem_of_finset_lem_21 g₀ (aux_sym_3013 g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => aux_lem_11772 (aux_sym_3013 g₀ b a) j _
  refine fun p q => of_matrix_linear_map_lem_2 g₀ (aux_sym_3013 g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (aux_le_lem_4786 g₀ (aux_sym_8675 g₀ b) (s.2.1.trans (aux_sym_4613 g₀ R)) (aux_le_lem_4786 g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 aux_sym_8753 => ⟨h (r.flip u)
    (fun j => (aux_sym_4713 0 j u u1).mono (up g₀ R 1 4)) (show aux_sym_10453 _ (r _ u) from aux_sym_10513.symm ▸ aux_sym_8753.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (aux_sym_4613 g₀ R)
    have v := fun j => aux_sym_4713 0 j _ (aux_lem_11772 b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => aux_lem_27073 g₀ (aux_sym_3013 g₀ b 3) (aux_sym_4713 2 j _ (aux_lem_1749 g₀ s u1 (aux_lem_11772 b k))) (aux_lem_27073 g₀ (aux_sym_3013 g₀ b 2)
        (aux_lem_2140 g₀ (aux_sym_8675 g₀ b) c (aux_sym_8753.mono (aux_sym_4613 g₀ R)) (v j)) (aux_lem_2140 g₀ (aux_sym_8675 g₀ b) c (v j) (aux_sym_8753.mono (aux_sym_4613 g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, aux_sym_10513, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => aux_sym_738 (aux_sym_6691 (aux_sym_3013 g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : aux_sym_6424} {K : AuxStruct41 E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.aux_sym_2504 β γ K) (cm : m ≤ R) (sβ : aux_sym_10453 R β)
include f cm sβ
omit ci in
theorem aux_sym_7444 {c : Matrix (Fin m) υ ℂ} (h : ∀ t, aux_sym_10453 R (β.map (K.s t) * c)) : aux_sym_10453 (F R) c := fun i q =>
  aux_sym_1952 g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => aux_sym_1539 _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem aux_sym_8277 {X : aux_sym_5908 → Matrix ι ι ℂ} {c : aux_sym_5046 m ℂ} (q : Q β X c) (s : ∀ σ, aux_sym_10453 R (X σ)) : aux_sym_10453 (F (F R)) c :=
  aux_sym_7444 g₀ (aux_sym_8675 g₀ b₀) ln f (cm.trans (aux_sym_4613 g₀ R)) (sβ.mono (aux_sym_4613 g₀ R)) fun t => (q (K.s t)).symm ▸ aux_lem_2140 g₀ b₀ ci (s _) (aux_sym_1539 _ sβ)
theorem of_complex_lem_15 {X : Matrix ι ι ℂ} {c : aux_sym_5046 m ℚ} (s : aux_sym_10453 R X) (e : β * aux_sym_9701 c = X * β) : AuxNs4330 (F (F R)) c := fun i j =>
  aux_sym_7484 (Rat.castHom ℂ) Rat.cast_injective (aux_sym_8277 g₀ b₀ ln ci f cm sβ (Q.aux_sym_138 e) (fun σ => aux_sym_1539 σ s) i j)
omit ci in
theorem aux_sym_9676 : aux_sym_10453 (F R) γ := fun i j => (K.aux_sym_5928 (.refl ℂ)).elim fun u _ => aux_sym_7484 (K.s u).toRingHom (K.s u).injective
  (aux_sym_7444 g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.aux_sym_8675]; split_ifs; exacts [aux_lem_24120 b₀ fun _ => aux_lem_14744 b₀, fun _ _ => aux_sym_738 (aux_sym_6691 b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem aux_sym_5441 [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.aux_sym_62, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem mvpoly_aeval_exists_of_matrix_lem (h_step_27162 : aux_sym_10453 R γ) (cd : K.d ≤ R) {h_step_15726 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (h_step_35557 : ∀ p q, aux_sym_1601 R (h_step_15726 p q)) :
    ∃ Ψ : aux_sym_5046 m (MvPolynomial (Fin m × Fin m) ℚ), AuxNs51 (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => h_step_15726.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.aux_sym_9404 p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.aux_sym_9945 p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.mvpoly_alg_hom_eq_lem_34 ((c * h_step_15726.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := aux_le_lem_4786 g₀ b₀ cm cm
    have z : ∀ {y : E}, aux_sym_1701 R (y : ℂ) → AuxNs30 (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      mvpoly_lem_295 (aux_sym_8505 (aux_sym_7484 (algebraMap E ℂ) Subtype.val_injective a) (aux_sym_4613 g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : AuxNs51 (F^[3] R) (b * x * c) := aux_lem_30822 g₀ (aux_sym_3013 g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (aux_lem_30822 g₀ (aux_sym_8675 g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => aux_sym_10128 (aux_sym_6691 (aux_sym_8675 g₀ b₀)) _) fun _ _ => aux_sym_2248 (z (h_step_27162 _ _)) (l1 2 one_le_two)
    have s2 : AuxNs51 (F^[4] R) (h_step_15726.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact aux_sym_2248 (of_mvpoly_card_lem_2 (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((aux_le_lem_4786 g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (aux_sym_6691 (aux_sym_3013 g₀ b₀ 3)) (fun i => s1 i.1 i.2) (aux_sym_2248 (aux_lem_29793 _ ⟨(h_step_35557 u v).1, fun w =>
          aux_lem_17504 (K := ℤ) ((h_step_35557 u v).2 w) (aux_sym_6691 b₀)⟩) (l 3))) (aux_le_lem_6280 g₀ (aux_sym_3013 g₀ b₀ 3))
    have aux_sym_7098 : AuxNs51 (F^[6] R) (c * h_step_15726.map (aeval fun i => (b * x * c) i.1 i.2) * b) := aux_lem_30822 g₀ (aux_sym_3013 g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (aux_lem_30822 g₀ (aux_sym_3013 g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => aux_sym_2248 (z (h_step_27162 _ _)) (l1 4 (by omega))) s2) fun _ _ => aux_sym_2248 (z (sβ _ _)) (l1 5 (by omega))
    refine aux_lem_23168 (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * h_step_15726.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact aux_sym_2248 (sum_of_card_lem_2 ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => aux_lem_29793 _ (aux_sym_7098 p q)) (aux_le_lem_6280 g₀ (aux_sym_3013 g₀ b₀ 6))
  convert f.ex (X := fun σ => h_step_15726.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.aux_sym_7739 k σ, f.aux_sym_7739 k τ, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9404 e, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9945 e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.aux_sym_7739 k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (h_step_15726.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = h_step_15726.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => aux_sym_5461 θ _ (h_step_15726 p q)]
omit g₀ b₀ ci f cm sβ
theorem aux_sym_816 (h : aux_sym_10637 F G) (ln : aux_sym_556 F) : aux_sym_3376 G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, h_step_24769⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have h_step_34083 : aux_sym_10453 R (aux_sym_5183.aux_sym_5955 U) := aux_lem_24120 b fun p => by
      split_ifs
      exacts [by simpa using aux_lem_17504 (K := ℂ) (c := -1) (by simpa using aux_sym_6691 b (k := 1)) (aux_sym_6691 b), aux_lem_14744 b]
    have tt : aux_sym_5183.aux_sym_5955 U * aux_sym_5183.aux_sym_5955 U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (aux_sym_3013 g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => aux_sym_8505 (h_step_24769 j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = aux_sym_9701 t *ᵥ Pi.single k 1 from (mulVec_single_one (aux_sym_9701 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact aux_lem_2140 g (aux_sym_8675 g b) (ci.trans (aux_sym_4613 g R)) (aux_lem_2140 g b ci h_step_34083 (h_step_24769 k)) (h_step_34083.mono (aux_sym_4613 g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ aux_sym_8505 (v i) (h.aux_sym_333 R 3)
  obtain ⟨K, γ, _, _, k⟩ := aux_sym_5183.S.aux_decl_203 M
  exact aux_sym_10453.mono (h.aux_sym_333 R 2) (of_complex_lem_15 g b ln ci k.f cm sβ s e)

end aux_sym_4729.aux_sym_5021.AuxNs4604
