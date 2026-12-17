import Proofs.MvPolynomial.MvpolyMatrixDetEq64
import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyMatrixDetLe33
import Proofs.Matrix.MatrixDetSubmoduleMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.aux_sym_7961 AuxNs924 IsLocalRing
open aux_sym_6390.aux_sym_8820 (aux_iff_lem_1783 of_complex_lem_714)
open aux_sym_7836 (AuxNs4060)
variable {R b : ℕ}

theorem aux_lem_12435 {s : AuxNs6498.AuxNs38} {l} {H : AuxNs4060 s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : aux_sym_6058 R)
    (sz : Sc R H.L) (e : aux_sym_4191 R 6 ≤ b) : ∃ 𝒬, C.MvpolyPrimeFinsetStruct b s H μ 𝒬 := by
  have σ := d.2.1
  have h := aux_le_lem_8616 hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := aux_lem_1106 H σ hR sz
  obtain ⟨c', c2, aux_sym_5807⟩ := subring_le_lem_3 H σ hR sz
  obtain ⟨c'', aux_sym_10146, -, aux_sym_6360⟩ := aux_lem_338 _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := aux_decl_913 σ sz h
  have aux_sym_6612 : R ≤ b := (aux_sym_2349 6 R).trans e
  have aux_sym_1252 : aux_sym_4191 R 3 ≤ b := (aux_lem_25700 (by omega) R).trans e
  have z : ∀ {x : ℤ}, aux_sym_7419 R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans aux_sym_6612)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (of_subring_lem_12 (le_max_left _ _) ok) g, fun μ =>
    ⟨ne_zero_of_subring_lem ⊤ g, fun h => aux_sym_5807 k (of_subring_lem_12 (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      complex_eq_zero_lem_16 AuxNs1677 aux_lem_11768 aux_lem_8875 aux_sym_10.aux_lem_7789 aux_sym_6671.aux_sym_4504.aux_sym_3159.aux_lem_14037 H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans aux_sym_6612, fun i j k => z (sz.c i j k)⟩,
    ((aux_le_lem_36 σ).trans sz.1).trans aux_sym_6612, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans aux_sym_1252, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 aux_sym_1252)⟩⟩, ⟨S, fun δ u i j => aux_sym_8505 (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [aux_sym_7419, pow_one]; omega
  have un : ∀ c ≤ aux_sym_6157 R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (aux_le_lem_616 h)).trans ((aux_lem_25700 (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (aux_le_lem_8309 h))).ne_zero
  have w : ∀ u : aux_sym_5046 s.N k, Commute u (aux_sym_5325 s k) ↔ auxDef_13741 H μ u := fun u => (aux_iff_lem_1762 h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (aux_sym_10.subring_lem (un c c1))
  obtain ⟨g', g1, g2⟩ := aux_sym_10.aux_lem_3476 (aux_lem_24504 σ sz h le_rfl k (un _ (aux_le_lem_3308 h (by omega)))).1.toAuxStruct77
    (aux_sym_5807 k (aux_sym_10.subring_lem (un c' (c2.trans (aux_le_lem_3308 h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_sym_6360 (aux_sym_1389 ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (aux_sym_10.subring_lem (un c'' (aux_sym_10146.trans (aux_le_lem_3308 h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨aux_sym_10939, u4⟩ := ne_zero_of_subring_lem ⊤ u u1
  rw [mul_one, one_mul] at aux_sym_8753
  exact ⟨u, ((sep u).1 aux_sym_10939).1, (w u).2 u4, ((sep u).1 aux_sym_10939).2, (congrArg (· * g) aux_sym_8753.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem aux_exists_lem_406 (o : auxDef_6810) (D : AuxStruct54) (hR : aux_sym_6058 R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : AuxNs6498.AuxNs38) (l : ℕ) (H : AuxNs4060 s.N l), ∃ ν 𝒬 E₀, C.MvpolyPrimeFinsetStruct b s H ν 𝒬 ∧ aux_sym_5171 D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, aux_sym_8407, ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩, aux_sym_6691⟩ := o D
  have h := aux_le_lem_8616 hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := aux_sym_1457 σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (aux_sym_10.aux_sym_87.aux_decl_130 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have aux_sym_8744 : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.aux_sym_8744 _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := aux_lem_12435 (s := ⟨s.N, H'.L, s.w, aux_sym_8744, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (aux_le_lem_8309 h)) sz (((aux_sym_4375.iterate 6 (aux_le_lem_616 h)).trans ((aux_eq_lem_6144 6 2).le.trans (aux_le_lem_5047 hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, aux_sym_8744, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, aux_sym_8407, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, aux_iff_lem_1783.1 (((aux_iff_lem_1783.2 hm).aux_decl_130 i).mul (aux_iff_lem_1783.2 (d1 ▸ f2))),
    fun x => by rw [← aux_sym_2616, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', aux_sym_9157], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.aux_sym_68 D.y₀) 0 fun j r => (aux_sym_3991 j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (aux_sym_3991 j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.aux_sym_905 D.y₀) = aux_sym_5325 s ℂ * (β' * E)
    rw [Matrix.mul_assoc, aux_sym_6691, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_5325, of_complex_lem_714.2 fun a j z => by rw [t a j z]]

end aux_sym_4729.aux_sym_5566
