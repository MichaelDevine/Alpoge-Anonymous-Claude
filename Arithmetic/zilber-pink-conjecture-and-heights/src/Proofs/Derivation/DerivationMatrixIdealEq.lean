import Proofs.Derivation.DerivationMvpolyMatrixEq60
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_5200
open Matrix MvPowerSeries aux_sym_6424
open aux_sym_7836 (AuxNs4060)

variable {n l p : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A : Type} [CommRing A]

theorem aux_eq_lem_7790 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : aux_sym_3583 n A) :
    ad H.L A (aux_sym_10281 p H μ A *ᵥ x) * aux_sym_10281 p H μ A = (p : A) • aux_sym_10281 p H μ A * ad H.L A x := by
  rw [aux_sym_10281, ← diagonal_smul]
  refine (aux_sym_5325 (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem aux_eq_lem_12416 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : aux_sym_3583 n A) :
    aux_sym_2935 p H μ A * ad H.L A (aux_sym_10281 p H μ A *ᵥ x) = (p : A) • ad H.L A x * aux_sym_2935 p H μ A := by
  ext i j
  simp only [aux_sym_2935, aux_sym_10281, mul_diagonal, diagonal_mul, sum_eq_lem_148, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.aux_sym_8744 q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem eq_zero_of_derivation_lem_70 (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem aux_lem_2763 (G : AuxStruct77 H μ A) (d : Derivation ℤ A A) {Z : aux_sym_3583 n A} (a : AuxNs1402 H μ Λ Z) (b : AuxNs1402 H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.aux_sym_105
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.aux_sym_105, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.aux_eq_lem_5927 (L := H.L) Z (d ∘ Z)
  rw [G.aux_sym_1303 a b, L.aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at h2
  rw [h1, aux_eq_lem_12750, eq_of_derivation_lem_610, ← h2, ← two_smul A, smul_smul, G.aux_sym_105, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.aux_sym_9805 a a b, smul_zero, add_zero]
theorem aux_eq_lem_6589 (d : aux_sym_10287 A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [aux_eq_lem_2000, aux_eq_lem_910, h0, h1]; ring
theorem aux_sym_5080 {I : Ideal A} {v : aux_sym_3583 n A} (M : aux_sym_5046 n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem aux_sym_6733 : ringHomDef_10 := fun n l H s => (aux_decl_173 s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (aux_sym_1486 p m A φ₀ hp h1 h2).1
  have G : AuxStruct77 H μ (aux_sym_4890 m A) := (hc.2 p μ hp cp w).2 _ _ (aux_sym_287 h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have aux_sym_2291 : IsAdicComplete (aux_sym_2169 (Fin m) A) (aux_sym_4890 m A) := inferInstance
  have h_step_53784 : ∀ i, (X i ^ (r + 1) : aux_sym_4890 m A) ∈ aux_sym_2169 (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (aux_mem_lem_1690 i) _ r.succ_pos
  have dX : ∀ i j, aux_decl_266 i (X j : aux_sym_4890 m A) = if i = j then 1 else 0 := fun i j => by
    rw [show aux_decl_266 i (X j : aux_sym_4890 m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have aux_sym_5884 : ∀ i j, aux_decl_266 i (φ (X j)) = if i = j then ((r + 2 : ℕ) : aux_sym_4890 m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, aux_eq_lem_910, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have h_step_7180 : ∀ i f, aux_decl_266 i (φ f) = ((r + 2 : ℕ) : aux_sym_4890 m A) * X i ^ (r + 1) * φ (aux_decl_266 i f) := fun i f => by
    rw [sum_eq_lem_499 h hp _ (aux_eq_zero_lem_644 i)]; simp only [aux_sym_5884, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → aux_sym_3583 n (aux_sym_4890 m A) := fun i => Pi.single (e i).1 1
  have aux_sym_6587 : ∀ i, AuxNs1402 H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, aux_decl_266 i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (aux_decl_266 i), aux_eq_zero_lem_1323]
  let Z : aux_sym_3583 n (aux_sym_4890 m A) := ∑ i, (X i : aux_sym_4890 m A) • u i
  have h_step_53872 : AuxNs1402 H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact aux_sym_6587 i c (right_ne_zero_of_mul y)
  have aux_sym_5989 : ∀ i, aux_decl_266 i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, aux_eq_lem_2000]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have aux_sym_4870 : auxDef_3608 H Λ g := hg ▸ aux_lem_31527 (of_ring_hom_lem_48 a₀ C) (G.aux_lem_4144 h_step_53872)
  have dg : ∀ i, g.map (aux_decl_266 i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, aux_eq_lem_12750, aux_lem_2763 G _ h_step_53872 (aux_sym_5989 i ▸ aux_sym_6587 i), aux_sym_5989, show (g₀.map C).map (aux_decl_266 i) = 0 from Matrix.ext fun _ _ => aux_eq_zero_lem_644 i _,
      zero_mul, zero_add, mul_assoc]
  set Q := aux_sym_10281 (r + 2) H μ (aux_sym_4890 m A) with hQ
  choose B hB using fun i => aux_lem_32468 aux_sym_2291 (fun v => (X i ^ (r + 1) : aux_sym_4890 m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact aux_mem_lem_1848 (h_step_53784 i) (aux_sym_5080 _ _ fun j _ => by simpa using aux_mem_lem_93 h hp (z j))
  have aux_sym_9892 : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : aux_sym_4890 m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_lem_27 aux_sym_4870)]
  refine ⟨m, ⟨X, aux_decl_266, B, φ, aux_sym_2935 _ H μ _ * g⟩, ⟨⟨aux_sym_287 h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI aux_sym_6695 x τ hτ => aux_sym_4369 hp h2 h3.2 hI aux_sym_6695 x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, aux_sym_4870, rfl⟩, h, fun i => ⟨rfl, aux_eq_zero_lem_644 i⟩, ?_⟩
  · refine aux_lem_465 aux_sym_2291 fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (aux_sym_6587 i c y).2, sub_zero]
      refine aux_mem_lem_1848 (h_step_53784 i) (aux_sym_5080 _ _ fun j y => aux_mem_lem_93 h hp (ih j fun y' => z ?_))
      rw [hQ, aux_sym_10281, mul_diagonal] at y
      simpa using add_mem ((aux_lem_28887 aux_sym_4870).2 c j (left_ne_zero_of_mul y)) y'
  · show aux_decl_266 i (B j c) - aux_decl_266 j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases aux_sym_9412 : i = j
    · subst aux_sym_9412
      have := congrFun (L.aux_eq_lem_10312 (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.aux_sym_105]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : aux_sym_4890 m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + aux_decl_266 i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : aux_sym_4890 m A) : aux_sym_4890 m A) • Q *ᵥ (φ ∘ aux_decl_266 i ∘ B j) := fun i j aux_sym_9412 => by
      have := congrArg (aux_decl_266 i ∘ ·) (aux_sym_9892 j)
      simp only [← mulVec_smul, aux_lem_25126] at this
      rw [dg, show Q.map (aux_decl_266 i) = 0 from eq_zero_of_derivation_lem_70 _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.aux_sym_1303 (aux_sym_6587 i) (aux_sym_6587 j), zero_add] at this
      rwa [show aux_decl_266 i ∘ (u j + B j) = aux_decl_266 i ∘ B j from funext fun c => by simp [du],
        show aux_decl_266 i ∘ ((X j ^ (r + 1) : aux_sym_4890 m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : aux_sym_4890 m A) : aux_sym_4890 m A) • φ ∘ aux_decl_266 i ∘ B j
          from funext fun c => aux_eq_lem_6589 (aux_decl_266 i) (r + 1) ((dX i j).trans (if_neg aux_sym_9412)) (h_step_7180 i (B j c)), mulVec_smul] at this
    have E := L.aux_sym_10576.aux_sym_1028 aux_sym_4870.1.2 (u i + B i) (u j + B j)
    rw [aux_sym_9892, aux_sym_9892, L.aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, aux_eq_lem_7790 w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, aux_eq_lem_10227, aux_eq_lem_1058, L.aux_sym_5935, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.aux_sym_1303 (aux_sym_6587 i) (aux_sym_6587 j), L.aux_eq_lem_10312 (B i) (u j)] at E
    let K : aux_sym_3583 n (aux_sym_4890 m A) := aux_decl_266 i ∘ B j - aux_decl_266 j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : aux_sym_4890 m A) : aux_sym_4890 m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ aux_decl_266 i ∘ B j - φ ∘ aux_decl_266 j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j aux_sym_9412, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm aux_sym_9412),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (det_lem_27 aux_sym_4870), one_mulVec] at F
    refine sub_eq_zero.1 (aux_lem_465 aux_sym_2291 (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact aux_mem_lem_1848 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (h_step_53784 i))) (aux_sym_5080 _ _ fun j _ => aux_mem_lem_93 h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (aux_sym_2935 _ H μ _ * g).map (aux_decl_266 i) + aux_sym_2935 _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, aux_decl_266 i (φ (X j)) • φ ∘ B j) * (aux_sym_2935 _ H μ _ * g)
    simp only [aux_sym_5884, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [aux_eq_lem_12750, show (aux_sym_2935 _ H μ _).map (aux_decl_266 i) = 0 from eq_zero_of_derivation_lem_70 _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.aux_sym_5935, aux_sym_4870.1.2, aux_sym_9892, L.aux_sym_8511, L.aux_sym_8511, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, aux_eq_lem_12416 w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (aux_sym_2935 _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, G.aux_eq_lem_8174, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.aux_eq_zero_lem_1359]⟩

end aux_sym_6671.aux_sym_4504.aux_sym_5200
