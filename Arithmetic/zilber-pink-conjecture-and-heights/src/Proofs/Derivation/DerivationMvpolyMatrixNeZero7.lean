import Proofs.Derivation.DerivationMvpolyMatrixEq58

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.P
open Matrix Complex MvPolynomial aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H aux_sym_6671.N.AuxNs2693 aux_sym_9078.aux_sym_3096
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL complexDef_375 auxDef_628)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_911)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 det_eq_of_matrix_lem_27)
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_4729.AuxNs4961 (aux_sym_151 up aux_sym_7269 aux_sym_2745 aux_eq_lem_6854 aux_le_lem_8047 aux_sym_7446)
open aux_sym_4729.aux_sym_7103 (aux_decl_275 aux_sym_1524 aux_decl_220 aux_decl_43 aux_sym_7403 AuxNs283 aux_decl_340 aux_decl_338 aux_sym_2072 aux_sym_1383 aux_sym_9700 aux_sym_3214 aux_sym_1315)
variable {D : AuxStruct54} {C : D.AuxNs171} {c : AuxStruct68 D} {k : ℕ} {α : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : aux_sym_6662 A c.N} {τ : aux_sym_10006 D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : aux_sym_2678 c y R τ e B G ν)
  (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347)
  (wo : aux_sym_298.complexDef_385) (wz : auxDef_628) (aux_sym_8253 : complexDef_375) (sl : SL) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685) (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (g : aux_sym_5668 C c k ζ z) (h : D.aux_sym_3590 y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : aux_sym_5344 C i₀ y ≠ 0) (hI : aux_decl_357 c (aux_decl_176 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he
variable {t : Fin (C.r 3) → aux_sym_10006 D} (ht : ∀ i, (t i).1 = aux_sym_5344 C i) (a : D.AuxNs199 D α) (b : aux_sym_192 D α y = y) (ch : aux_sym_6671.N.aux_sym_8136) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3)
  (aux_sym_3558 : F.linIndepComplexCardDef) (pd : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_7) {aux_sym_6930 : ℕ} (J₀ : aux_sym_1383 C c k aux_sym_6930 ζ z y α)
include ht a b ch h_step_5116 aux_sym_3558 pd J₀
theorem mvpoly_det_ne_zero_lem_2 : ∃ ψ, R.Sub ψ (G * aux_decl_38 α * B) ∧ ∃ l, l = (G * aux_decl_38 α * B).det ^ k ∧ (∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ aux_sym_4729.A 2 aux_sym_6930 ∧ aux_sym_4729.AuxNs30 (aux_sym_4729.A 70 aux_sym_6930) P ∧
      ∀ t r, aux_sym_4729.AuxNs30 (aux_sym_4729.A 70 aux_sym_6930) (Q t r)) ∧
    (∀ t, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 72 aux_sym_6930) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * aux_sym R ((fun i => e' * τ (t i)) ∘ I) = aux_sym R ((fun i => e' * τ (t i)) ∘ I) * aux_sym_7739 1 0 (G * aux_decl_38 α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := aux_lt_lem_659 c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := mvpoly_complex_le_lem_4 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b ch h_step_5116 aux_sym_3558 pd J₀
  generalize G * aux_decl_38 α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => aux_sym_2364 (.inl i) _ (ht i)
  have aux_sym_7858 := fun i => aux_sym_2364 (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have aux_sym_755 := fun i => (aux_sym_7858 i).trans (e1 i _ rfl)
  have aux_sym_6595 : R.ev e' * aux_sym_5344 C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have aux_sym_8197 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [aux_sym_755, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, aux_sym_6595, smul_eq_mul, mul_one]
  have aux_sym_7933 : T.det ^ k ≠ 0 := by
    rw [← aux_sym_8197, aux_sym_7858, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one aux_sym_6595) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (aux_sym_6258 cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, aux_sym_8197 ▸ p2 _, aux_sym_7933, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, aux_sym_838, fun i => ⟨e2 i, aux_sym_755 i⟩,
    fun a t => (aux_sym_7726 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ aux_sym_7933 _).symm, ?_⟩
  · exact aux_decl_43 J₀.sd.1.1 (aux_sym_1524 (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_8197 ▸ p2 _ : aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) _))) (by
      rw [of_apply, aeval_eq_of_mvpoly_lem_45]; exact aux_decl_338 J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => aux_sym_1524 (p2 t))
  rw [smul_mul_assoc, inv_smul_eq_iff₀ aux_sym_7933, ← aux_eq_lem_5126 s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (aux_sym_7726 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), aux_sym_838, one_mul, map_sum, e2, aux_sym_755, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((aux_sym_7726 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), aux_sym_838, one_mul, map_sum, e2, aux_sym_755, Derivation.map_smul, map_smul] at this
    exact this.symm
variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_step_37974 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → aux_decl_38 α *ᵥ v = μ • v → O.valuation μ = γ)
include h_step_37974 hγ
theorem det_complex_ne_zero_of_i_sup_lem (aux_sym_1143 : aux_sym_4729.aux_sym_7103.auxDef_12607) (sp : ⨆ μ, Module.End.eigenspace (aux_decl_38 α).mulVecLin μ = ⊤) : ∃ (P : aux_sym_5046 c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * aux_decl_38 α * (B * P) = diagonal Λ ∧ (∀ a, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 30 (aux_sym_4729.A 72 aux_sym_6930)) (Λ a)) ∧
      ∀ i j, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 30 (aux_sym_4729.A 72 aux_sym_6930)) (aux_sym (aux_sym_10091 R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, aux_sym_2364, -, J, aux_sym_7167, -, aux_sym_4350⟩ :=
    mvpoly_det_ne_zero_lem_2 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b ch h_step_5116 aux_sym_3558 pd J₀
  obtain ⟨P, Λ, p, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_1143 _ _ J _ _ (aux_sym_7269 J₀.sd.1.1) (aux_sym_151 (by have := J₀.sd.2.2.2; have := w.1; omega)) aux_sym_7167
    (fun i => by have := aux_sym_1524 (k := 72) (p2 (u (I i))); rwa [(aux_sym_2364 _).1] at this) (det_ne_zero_lem_44 X wo w h0 hI he ht) aux_sym_4350
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * aux_decl_38 α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.aux_sym_8248 a b).2.2, ← mulVec_mulVec,
        show aux_decl_38 α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_step_37974.ne ((map_one _).symm.trans (eq_of_complex_lem_1063 X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← aux_sym_1323]; simp only [Matrix.mul_assoc], aux_sym_1492,
    (aux_lem_30637 R P _).symm ▸ aux_sym_4257⟩
theorem le_of_complex_lem_27 (li : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_5) (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) {Λ : Fin c.N → ℂ} (d : G * aux_decl_38 α * B = diagonal Λ) (aux_sym_1492 : ∀ a, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 102 aux_sym_6930) (Λ a))
    (aux_sym_4257 : ∀ i j, aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 102 aux_sym_6930) (aux_sym R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ aux_sym_4729.A 160 aux_sym_6930, ∀ M, N.aux_sym_1601 (aux_sym_9700 (aux_sym_4729.A 110 aux_sym_6930)) (R.aux_sym_5969 (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, aux_sym_7933, ι, _, Γ, u, u', P, Q, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, J, -, aux_sym_7167, aux_sym_4350⟩ :=
    mvpoly_det_ne_zero_lem_2 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b ch h_step_5116 aux_sym_3558 pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => eq_of_complex_lem_1063 X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s aux_sym_4350
  have aux_sym_8675 := J₀.sd.1.1
  obtain ⟨aux_sym_5336, -, aux_sym_5555, -⟩ := kf _ (aux_sym_7269 aux_sym_8675 (j := 110))
  have aux_sym_7014 := p1.1
  have aux_sym_619 : c.N ≤ aux_sym_6930 := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (aux_sym_4729.A 120 aux_sym_6930) _ (aux_sym_7269 aux_sym_8675) (aux_sym_5336.up (aux_eq_lem_6854.trans_le (aux_le_lem_8047 (by decide))))
    (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
    (Nat.factorial_pos _) (aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 (aux_sym_4729.AuxNs4961.ad aux_sym_8675 (aux_le_lem_8047 (by decide)) (aux_sym_2745 aux_sym_8675 (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨aux_sym_5555 _ (aux_sym_1524 (p1.2.1.2 ν)), fun t r => aux_sym_5555 _ (aux_sym_1524 ((p1.2.2 t r).2 ν))⟩) (aux_sym_5555 _ (aux_sym_1524 l1)) (fun i => ⟨aux_sym_5555 _ (aux_sym_1524 (aux_sym_1492 i)), fun r => by
    rw [Function.comp_apply, (aux_sym_2364 _).1]; exact aux_sym_5555 _ (aux_sym_1524 (aux_sym_4257 r i.succ))⟩) (fun t => aux_sym_5555 _ (aux_sym_1524 (p2 t))) aux_sym_838 aux_sym_7726 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (aux_sym_2364 _).1, (aux_sym_2364 _).2, eq_of_complex_lem_549, finset_list_eq_of_complex_lem_2 s, mul_assoc]) fun w' n => by
    have aux_sym_3482 : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (aux_sym R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from aux_sym_7167, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, aux_sym_4350, smul_mul_assoc, one_mul, ← mul_one (_ • aux_sym R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, eq_of_complex_lem_445,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ aux_sym_7933) (mul_ne_zero (det_ne_zero_lem_44 X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := aux_sym_3482.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_step_37974 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_step_37974.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨m, f.trans_eq aux_eq_lem_6854, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (aux_sym_2364 i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ h_step_37974 hγ in
theorem aux_lem_22138 (ex : matrixDetAlgHomDef) (aux_sym_1143 : aux_sym_4729.aux_sym_7103.auxDef_12607) (li : aux_sym_4729.aux_sym_7103.mvpolyDetComplexDef_5) (sz : aux_sym_4729.aux_sym_7103.auxDef_2568) (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) : aux_sym_4729.aux_sym_7103.aux_sym_3950 :=
    fun D C c k w aux_sym_6930 ζ z y g₀ J₀ => by
  classical
  have g := J₀.aux_sym_10449.1
  have h := J₀.sd.2.1.1
  have aux_sym_8675 := J₀.sd.1.1
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩ : c.N ≤ aux_sym_6930 ∧ k ≤ aux_sym_6930 ∧ C.r 3 ≤ aux_sym_6930 := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929, aux_sym_3541, aux_sym_3114, aux_sym_8301⟩ := ex D c y h.1
  have X₀ : aux_sym_2678 c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, aux_sym_9368, ⟨aux_sym_9616, aux_sym_647⟩, ⟨aux_sym_3929, one_ne_zero⟩, aux_sym_3541, fun k f w q => (one_smul _ _).trans (aux_sym_3114 k f w q), aux_sym_8301⟩
  have aux_sym_3389 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, aux_sym_5344 C i y ≠ 0 := Function.ne_iff.1 (aux_sym_3389.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, aux_decl_357 c (aux_decl_176 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl aux_sym_3389 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → aux_sym_10006 D, ∀ i, (t i).1 = aux_sym_5344 C i := ⟨fun i => ⟨aux_sym_5344 C i, aux_sym_3389.aux_sym_5811 i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, h_step_37974, hγ⟩ := J₀.aux_sym_10648
  obtain ⟨P, Λ, p, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := det_complex_ne_zero_of_i_sup_lem X₀ a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a₀ b₀ ch h_step_5116 aux_sym_3558 pd J₀ h_step_37974 hγ aux_sym_1143 sp
  rw [aux_eq_lem_6854] at aux_sym_1492 aux_sym_4257
  have X := X₀.aux_sym_10091 p
  replace he : e' = ((aux_sym_10091 R₀ P).ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ • e ^ k := he
  generalize aux_sym_10091 R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he aux_sym_1323 aux_sym_4257
  obtain ⟨c₁, f₁, H₁⟩ := le_of_complex_lem_27 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a₀ b₀ ch h_step_5116 aux_sym_3558 pd J₀ h_step_37974 hγ li kf aux_sym_1323 aux_sym_1492 aux_sym_4257
  have aux_sym_5737 := det_ne_zero_lem_44 X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_step_5294 := X.ne.2
  have PD : ∀ α, D.AuxNs199 D α → aux_sym_192 D α y = y → ∃ ψ, R.Sub ψ (G * aux_decl_38 α * B) ∧ ∀ i (f : aux_sym_10006 D), f.1 = aux_sym_273 α k (aux_sym_5344 C i) →
      e' * τ f = (G * aux_decl_38 α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := aux_lem_17680 X a2 hc ce cn lv aux_sym_10256 aux_sym_1033 aux_sym_9575 wo wz aux_sym_8253 sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * aux_sym_5344 C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 110 aux_sym_6930) z' := by
    obtain ⟨Q, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := J₀.aux_sym_10449.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, h_step_13676, -⟩ := J₀.aux_sym_10818
    have a1 : aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 9 aux_sym_6930) (z * aux_decl_357 c (aux_sym_5344 C ∘ I) y ^ k / aux_sym_5344 C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [aux_sym_2337 y h.1, div_eq_inv_mul, ← inv_pow, ← aux_sym_4804.aux_lem_5346 aux_sym_9003]
      exact aux_decl_338 aux_sym_8675 ((Fintype.card_fin _).trans_le (aux_sym_151 aux_sym_2634)) ⟨aux_sym_9003.totalDegree_le.trans (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun ν => aux_decl_275 (aux_sym_6212 ν)⟩
        fun i => aux_sym_1524 (j := 1) (by have := aux_decl_340 aux_sym_8675 h_step_13676 i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := aux_decl_43 aux_sym_8675 (aux_sym_1524 (k := 109) a1) (aux_sym_1524 (aux_sym_4729.AuxNs924.aux_lem_4805 (AuxNs283 aux_sym_8675 (aux_sym_2072 aux_sym_8675 ((Fintype.card_fin _).trans_le (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)) aux_sym_4257) (aux_sym_151 aux_sym_619))))
    rw [aux_sym_4404 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : aux_decl_357 c (aux_sym_5344 C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * aux_decl_357 c (aux_sym_5344 C ∘ I) y)) ^ k)⁻¹
    have aux_sym_3731 := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_step_5294
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz aux_sym_3731 ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨aux_sym_5336, -, aux_sym_5555, -⟩ := kf _ (aux_sym_7269 aux_sym_8675 (j := 110))
  have aux_sym_3657 : aux_sym_9700 aux_sym_6930 ≤ aux_sym_9700 (aux_sym_4729.A 110 aux_sym_6930) := aux_sym_4729.aux_sym_7103.aux_sym_9357 (aux_sym_151 le_rfl)
  replace aux_sym_5555 := aux_sym_5555 _ az
  have m0 := Nat.factorial_pos (aux_sym_4729.A 110 aux_sym_6930 + 1)
  have m1 : (aux_sym_4729.A 110 aux_sym_6930 + 1).factorial ≤ aux_sym_4729.A 112 aux_sym_6930 := aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 (aux_sym_4729.AuxNs4961.ad aux_sym_8675 le_rfl (aux_sym_2745 aux_sym_8675 (by decide)))
  replace aux_sym_5336 : aux_sym_3214 _ (aux_sym_4729.A 250 aux_sym_6930) := aux_sym_5336.up (aux_eq_lem_6854.trans_le (aux_le_lem_8047 (by decide)))
  generalize (aux_sym_4729.A 110 aux_sym_6930 + 1).factorial = m, aux_sym_9700 (aux_sym_4729.A 110 aux_sym_6930) = K at aux_sym_5336 aux_sym_5555 aux_sym_3657 m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz aux_sym_6930 K c.N k aux_sym_8675 (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ aux_sym_4729.A 250 aux_sym_6930, aux_sym_1315 c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, (aux_sym_1315.aux_decl_6.add (((aux_sym_1315.const 2).mul (aux_sym_1315.aux_decl_6.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨aux_sym_5336, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (det_eq_lem_75 R _).trans_ne aux_sym_5737⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := le_of_complex_lem_76 (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, aux_sym_8753, aux_sym_10939⟩ := H₂ A R _ {α // aux_sym_8996 D q α ∧ aux_sym_192 D α y = y ∧ aux_sym_4729.aux_sym_7103.aux_sym_235 (aux_sym_9700 aux_sym_6930) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * aux_decl_38 α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (of_complex_lem_472 pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact aux_sym_2788.up aux_sym_5555 ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, aux_sym_1247⟩ := α.2.2.2.up aux_sym_3657 (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.aux_sym_8248 a₀ b₀).2.1, aux_sym_1323, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * aux_decl_38 α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_1247, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * aux_decl_38 α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ aux_sym_2788.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ aux_lem_20205))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, aux_sym_8753.trans le, fun x o => (aux_sym_10939 x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, w', n', rfl⟩
  refine ⟨(⟨α, aux_sym_9003, aux_sym_6212⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := aux_lt_lem_659 c lv wo sl w aux_sym_9003.1
  have f₀ : ∀ i, D.AuxStruct153 M' k ((aux_sym_5344 C ∘ a.1) i) := fun i => of_complex_lem_968 lv d' (of_complex_lem_817 w (a.1 i))
  have tt : Subtype.val ∘ t = aux_sym_5344 C := funext ht
  let w₁ : aux_sym_10006 D := ⟨_, (aux_lem_5968 c wo (aux_sym_2698 _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : aux_sym_10006 D := ⟨_, (aux_lem_5968 c wo f₀).1⟩
  have e1 := X.aux_sym_197 he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (aux_decl_357 c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.aux_sym_197 he (t ∘ a.1) w₂ (congrArg (aux_decl_357 c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext aux_sym_2337
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.aux_sym_9735 F).det)
    ((congrArg (Function.update _ _) (s2 α aux_sym_9003.1 aux_sym_6212.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, aux_sym_8598 w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_step_5294)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end aux_sym_6671.aux_sym_7103.P
