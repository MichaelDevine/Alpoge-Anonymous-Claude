import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.PolynomialRings.ROpt
import Proofs.ArtinGalois.PArtinGaloisDet
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1818
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 IsMatrixLinearEqPred1538)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem matrix_linear_eq_lem_7370 (h : ArtinGaloisNs2632 ℂ R a u) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a u := fun j => (h j).imp fun _ p => ⟨polynomial_rings_eq_lem_1320 p.1 l, p.2⟩
theorem polynomial_rings_eq_lem_2240 (l : 1 ≤ R) : ArtinGaloisNs2632 ℂ R a (0 : ℂ) := polynomial_rings_eq_lem_2100 (φ := Prod.snd) (fun _ => K.P.matrix_linear_eq_lem_5714 (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem polynomial_rings_eq_lem_1738 {f : σ → β} (h : ∀ i, ArtinGaloisNs2632 ℂ R a (f i)) : ArtinGaloisNs2632 ℂ R a f := fun j => h j.1 j.2
theorem polynomial_rings_eq_lem_4326 {γ : Type} [MatrixLinearNs44 ℂ γ] {v : γ} (h : ArtinGaloisNs2632 ℂ R a u) (h' : ArtinGaloisNs2632 ℂ R a v) : ArtinGaloisNs2632 ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem matrix_linear_eq_lem_13836 [CoreArithmeticNs1070 s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z (z i) :=
  polynomial_rings_eq_lem_2100 (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (mvpoly_poly_coeff_ne_zero_lem s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : IsMatrixLinearEqPred1538 s.F)
include r1
theorem core_arithmetic_eq_lem_154 (φ : β → ℂ → ℂ) [h : CoreArithmeticNs226 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) a c :=
  have b : diff_deriv_eq_lem ℂ α + diff_deriv_eq_lem ℂ β ≤ s.convex_measure_le_lem_54 k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.computable_eq_lem_30 k ▸ r1 α β _ (s.abs_lt_lem_418 k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (polynomial_rings_eq_lem_2100 (h.up l).h e n)
variable [CoreArithmeticNs1070 s (Fintype.card σ) 0] (h : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z c) (h' : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z c')
theorem sum_prop_lem_84 [CoreArithmeticNs1070 s n 0] {f g : Fin n → ℂ} (h : ∀ i, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z (f i)) (h' : ∀ i, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z (g i)) (l : 9 ≤ k := by omega) :
    ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) z (∑ i, f i * g i) :=
  core_arithmetic_eq_lem_154 r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (polynomial_rings_eq_lem_4326 (polynomial_rings_eq_lem_1738 h) (polynomial_rings_eq_lem_1738 h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem artin_galois_eq_lem_2288 [CoreArithmeticNs1070 s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : CoreArithmeticNs1920 n ℂ} (h : ∀ i j, ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 2)) z (Y i j) :=
  s.computable_eq_lem_30 (k + 1) ▸ r1 _ (CoreArithmeticNs1920 n ℂ) _ (s.abs_lt_lem_418 _) (absDef s _ _) (absDef s _ _) z J _ (matrix_linear_eq_lem_7370 (fun p => h p.1 p.2.1 p.2.2) s.up) (matrix_linear_eq_lem_7370 (fun _ => ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386
    ((σ → ℂ) × CoreArithmeticNs1920 n ℂ) (CoreArithmeticNs1920 n ℂ) _ (s.abs_lt_lem_418 k) (absDef s _ _) (absDef s _ _) (fun _ p => p.1.2 * p.2 = 1) (polynomial_rings_mem_lem_620 s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.computable_eq_lem_30 k).symm))
theorem polynomial_rings_le_lem_1944 [CoreArithmeticNs1070 s n 0] (n0 : 0 < n) (h : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 k) z (c ^ n)) (l : 9 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) z c :=
  core_arithmetic_eq_lem_154 r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem artin_galois_eq_lem_5204 (l : 9 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) z (c * c') :=
  core_arithmetic_eq_lem_154 r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (polynomial_rings_eq_lem_4326 h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem abs_eq_lem_586 (l : 9 ≤ k := by omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact polynomial_rings_eq_lem_2240 (K.P.IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))
  exact core_arithmetic_eq_lem_154 r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (polynomial_rings_eq_lem_4326 h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem mvpolyPolySqrtDef {D : PolynomialRingsNs280} {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n : ℕ} (c c' : MatrixLinearNs2048.MatrixLinearNs44 μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : CoreArithmeticNs1920 n B} (matrix_eq_zero_lem_168 : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (witt_subspace_eq_lem_336 : ∀ b i, Q 0 (J b i))
    (core_arithmetic_exists_lem_182 : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => witt_subspace_eq_lem_336 _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, matrix_eq_zero_lem_168]; exact sum_exists_lem_66 b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → IsPolynomialRingsEqPred490 D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(core_arithmetic_exists_lem_182 _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((core_arithmetic_exists_lem_182 _ _ (a _)).2 j).1, ((core_arithmetic_exists_lem_182 _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, sum_eq_lem_792 c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem polynomial_rings_eq_lem_4984 {f} (h : M.PolynomialRingsNs90 m R f) (l : R ≤ R') : M.PolynomialRingsNs90 m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨polynomial_rings_eq_lem_1320 p.1 l, p.2⟩, k.2.2.2⟩
theorem polynomial_rings_eq_lem_1476 (h : CoreArithmeticNs4008 ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbers, PolynomialRingsNs8 R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, core_arithmetic_ne_zero_lem_70⟩ := K.R.opt P
  have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (polynomial_rings_eq_lem_4492 m ξ, t) (map (algebraMap AlgebraicNumbers ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (polynomial_rings_eq_lem_4492 m ξ) : MvPolynomial m.κ AlgebraicNumbers →ₐ[AlgebraicNumbers] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (core_arithmetic_ne_zero_lem_70 ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at matrix_linear_prop_of_mvpoly_poly_lem_276
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((matrix_linear_prop_of_mvpoly_poly_lem_276 _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap AlgebraicNumbers ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.polynomial_rings_eq_of_coeff_lem_18 (algebraMap AlgebraicNumbers ℂ) (coeff_map (algebraMap AlgebraicNumbers ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← matrix_linear_prop_of_mvpoly_poly_lem_276, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end PureShimuraBounds.C.PolynomialRingsNs1818
