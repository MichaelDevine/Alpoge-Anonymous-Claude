import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero20
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly138
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.C.AuxNs5435
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924
open aux_sym_4702 (aux_sym_6157 aux_sym_4014)
open M (aux_sym_6799 aux_sym_67 complexDef_498)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem complex_lem_202 (h : aux_sym_9152 ℂ R a u) (l : R ≤ R') : aux_sym_9152 ℂ R' a u := fun j => (h j).imp fun _ p => ⟨aux_sym_2248 p.1 l, p.2⟩
theorem complex_lem_129 (l : 1 ≤ R) : aux_sym_9152 ℂ R a (0 : ℂ) := aux_lem_9572 (φ := Prod.snd) (fun _ => K.P.aux_lem_13574 (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem complex_lem_97 {f : σ → β} (h : ∀ i, aux_sym_9152 ℂ R a (f i)) : aux_sym_9152 ℂ R a f := fun j => h j.1 j.2
theorem complex_lem_215 {γ : Type} [AuxNs165 ℂ γ] {v : γ} (h : aux_sym_9152 ℂ R a u) (h' : aux_sym_9152 ℂ R a v) : aux_sym_9152 ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem complex_lem_383 [aux_sym_2733 s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 k) z (z i) :=
  aux_lem_9572 (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (aux_sym_68 s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : complexDef_498 s.F)
include r1
theorem aux_decl_224 (φ : β → ℂ → ℂ) [h : aux_sym_360 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : aux_sym_9152 ℂ (s.aux_sym_326 k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a c :=
  have b : aux_decl_368 ℂ α + aux_decl_368 ℂ β ≤ s.aux_sym_326 k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.aux_decl_289 k ▸ r1 α β _ (s.aux_sym_8675 k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (aux_lem_9572 (h.up l).h e n)
variable [aux_sym_2733 s (Fintype.card σ) 0] (h : aux_sym_9152 ℂ (s.aux_sym_326 k) z c) (h' : aux_sym_9152 ℂ (s.aux_sym_326 k) z c')
theorem complex_sum_lem_28 [aux_sym_2733 s n 0] {f g : Fin n → ℂ} (h : ∀ i, aux_sym_9152 ℂ (s.aux_sym_326 k) z (f i)) (h' : ∀ i, aux_sym_9152 ℂ (s.aux_sym_326 k) z (g i)) (l : 9 ≤ k := by omega) :
    aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) z (∑ i, f i * g i) :=
  aux_decl_224 r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (complex_lem_215 (complex_lem_97 h) (complex_lem_97 h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem aux_lem_7421 [aux_sym_2733 s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : aux_sym_5046 n ℂ} (h : ∀ i j, aux_sym_9152 ℂ (s.aux_sym_326 k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 2)) z (Y i j) :=
  s.aux_decl_289 (k + 1) ▸ r1 _ (aux_sym_5046 n ℂ) _ (s.aux_sym_8675 _) (aux_sym_5 s _ _) (aux_sym_5 s _ _) z J _ (complex_lem_202 (fun p => h p.1 p.2.1 p.2.2) s.up) (complex_lem_202 (fun _ => ((AuxNs366.aux_lem_6471
    ((σ → ℂ) × aux_sym_5046 n ℂ) (aux_sym_5046 n ℂ) _ (s.aux_sym_8675 k) (aux_sym_5 s _ _) (aux_sym_5 s _ _) (fun _ p => p.1.2 * p.2 = 1) (aux_sym_10488 s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.aux_decl_289 k).symm))
theorem complex_lem_390 [aux_sym_2733 s n 0] (n0 : 0 < n) (h : aux_sym_9152 ℂ (s.aux_sym_326 k) z (c ^ n)) (l : 9 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) z c :=
  aux_decl_224 r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem aux_lem_16807 (l : 9 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) z (c * c') :=
  aux_decl_224 r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (complex_lem_215 h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem complex_lem_154 (l : 9 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact complex_lem_129 (K.P.aux_sym_105 (s.aux_sym_8675 _))
  exact aux_decl_224 r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (complex_lem_215 h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem aux_sym_4938 {D : AuxStruct54} {K : aux_sym_2962.AuxStruct76 D} {μ : aux_sym_601 K} {n : ℕ} (c c' : aux_sym_7961.AuxNs165 μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : aux_sym_5046 n B} (aux_sym_5952 : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (aux_sym_1323 : ∀ b i, Q 0 (J b i))
    (aux_sym_1492 : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => aux_sym_1323 _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, aux_sym_5952]; exact sum_lem_72 b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → aux_sym_3583 D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(aux_sym_1492 _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((aux_sym_1492 _ _ (a _)).2 j).1, ((aux_sym_1492 _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, sum_eq_lem_272 c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem aux_lem_8788 (h : aux_sym_67 m R) (l : R ≤ R') : aux_sym_67 m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_sym_7434 {f} (h : M.AuxNs367 m R f) (l : R ≤ R') : M.AuxNs367 m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨aux_sym_2248 p.1 l, p.2⟩, k.2.2.2⟩
theorem ring_hom_complex_eq_lem_9 (h : aux_sym_11009 ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ aux_sym_4014, AuxNs30 R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, aux_sym_838⟩ := K.R.opt P
  have aux_sym_5830 : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (aux_sym_6799 m ξ, t) (map (algebraMap aux_sym_4014 ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (aux_sym_6799 m ξ) : MvPolynomial m.κ aux_sym_4014 →ₐ[aux_sym_4014] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (aux_sym_838 ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at aux_sym_5830
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((aux_sym_5830 _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap aux_sym_4014 ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.aux_sym_7484 (algebraMap aux_sym_4014 ℂ) (coeff_map (algebraMap aux_sym_4014 ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← aux_sym_5830, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end aux_sym_4729.C.AuxNs5435
