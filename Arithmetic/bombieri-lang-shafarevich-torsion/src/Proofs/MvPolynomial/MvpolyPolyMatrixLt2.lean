import Proofs.MvPolynomial.MvpolyPolyRingHom20
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial Filter AuxNs Matrix aux_sym_4567
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
noncomputable section
variable {κ : Type} [Field κ]

theorem aux_sym_4567.aux_lt_lem_964 {m : ℕ} {ι : Fin 3 → aux_sym_7951 κ 1} {q : aux_sym_7951 κ 2} (h : aux_sym_7730 m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (aux_iff_lem_1376.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem aux_sym_4567.aux_le_lem_2597 {f : aux_sym_328 κ 2} {b m ι q} {φ : ℕ → aux_sym_328 κ 1} (h : AlgHomStruct4 f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).aux_sym_8135 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← eval_eq_lem_132]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (aux_lt_lem_964 p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem aux_sym_4567.aux_exists_lem_473 {φ : ℕ → aux_sym_328 κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : aux_sym_328 (AuxNs4682 κ) 1, ∀ i, AuxNs6770 (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := aux_sym_904 (.of_forall h)
  choose F a using fun i => aux_lem_21994 (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (eventually_eval_iff_of_mvpoly_lem_2 a).2 (.of_forall fun n => (φ n).aux_sym_8135)⟩, a⟩
def aux_sym_4567.aux_sym_3670 (kt : Subfield κ) : Subfield (AuxNs4682 κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem aux_sym_4567.mem_of_subfield_eventually_lem {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in aux_decl_312, s n ∈ kt) : π s ∈ aux_sym_3670 kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, aux_sym_10723.2 hr⟩
theorem aux_sym_4567.of_subfield_lem_4 {kt : Subfield κ} (h : AuxNs2883 kt) : AuxNs2883 (aux_sym_3670 kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := aux_surjective_lem_5 c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (AuxNs4682 κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (AuxNs4682 κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine mem_of_subfield_eventually_lem (((aux_sym_2549.1 a).and (eventually_iff_lem_6.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem aux_sym_4567.aux_sym_10726 (ι : Fin 3 → aux_sym_7951 κ 1) (t : Fin 2 → κ) : aux_sym_283 ι t = fun i => eval t (ι i) := by
  funext i
  rw [aux_sym_283, aeval_eq_eval]
theorem aux_sym_4567.of_mvpoly_matrix_lem_12 [IsAlgClosed κ] [CharZero κ] (aux_sym_5256 : auxDef_2537) {f : aux_sym_328 κ 2} {m} {ι : Fin 3 → aux_sym_7951 κ 1} {q} {Y : Set (aux_sym_3077 → κ)}
    (p : aux_sym_7730 m ι q) (aux_sym_2778 : ∀ z ∈ Y, z ∘ .inl = aux_sym_283 ι (z ∘ .inr)) (y2 : ∀ G : aux_sym_7951 κ 1, AuxNs781 G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : auxDef_10044 f Y) {l : ℕ} {ψ : aux_sym_328 κ 1} {R : Finset (MvPolynomial aux_sym_3077 κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : AuxNs1361 f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, aux_sym_5085 R (aux_sym_283 ι t) (M *ᵥ t)) {P : MvPolynomial aux_sym_3077 κ} (hP : P ∈ R)
    {G : aux_sym_7951 κ 2} (g1 : AuxNs781 G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial aux_sym_3077 κ, (∀ i, AuxNs6196 (A i) (0, 1)) ∧
      ∀ (z : aux_sym_3077 → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : aux_sym_3077)
  have h3 : ∀ z ∈ Y, aux_sym_5085 R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), aux_sym_2778 z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((aux_sym_5256 κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (AuxNs781.mvpoly_eq_lem_164 hh ne).1
    have w := a z hz s P hP
    rw [aux_sym_2778 z hz, aux_sym_10726, aeval_eq_eval] at w
    rw [eval_eq_lem_132, g2] at u
    exact u w
  · obtain ⟨H, hH, aux_sym_2954⟩ : ∃ H : aux_sym_7951 κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← aux_sym_2954, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (AuxNs781.mvpoly_eq_lem_164 hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [aux_sym_2954, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem aux_lem_28218 : aux_decl_589 := by
  intro aux_sym_5256 κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (AuxNs4682 κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have aux_sym_2745 : ∀ {τ : Type} (G : MvPolynomial τ κ), AuxNs6770 (fun _ => G) (map (algebraMap κ (AuxNs4682 κ)) G) := AuxNs6770.const
  have aux_sym_5461 : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (aux_sym_2745 G).eval y
  choose m' m1 aux_sym_1112 using fun j => aux_sym_904 (m := fun n => m (n + j)) (.of_forall fun n => (h.aux_sym_1457.pr _).1)
  choose ι' q' p1 p2 aux_sym_838 using fun j => aux_lem_15200 (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((aux_sym_1112 j).mono fun n e => e ▸ (h.aux_sym_1457.pr _).2)
  choose φ' f1 using fun j => aux_exists_lem_473 (φ := fun n => φ (n + j)) fun n => aux_le_lem_2597 h.aux_sym_1457 _
  have fin : ∀ G : aux_sym_7951 κ 2, (∀ᶠ n in aux_decl_312, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (aux_lem_12998 (fun n => (h.aux_sym_1457.pr n).2.prime) h.ne ne) d
  have h_step_5256 : ∀ t : ℕ → Fin 2 → κ, aux_sym_283 (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => aux_sym_283 (ι n) (t n) i :=
    fun t => by simp only [aux_sym_10726]; exact funext fun i => (p2 0 i).eval t
  refine ⟨AuxNs4682 κ, _, aux_decl_184, _, aux_sym_3670 kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, of_subfield_lem_4 hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((aux_sym_838 0).aux_sym_148 (aux_sym_2745 G) d), fun l Z aux_sym_7933 z0 aux_sym_7014 aux_sym_619 t t' t0 a => ?_,
    fun l ψ R M h_step_44255 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.aux_sym_1457.step
    exact ⟨π fun n => c (n + j), fun i => ((AuxNs6770.aux_decl_5 (f1 j) (p2 (j + 1) i)).eq ((AuxNs6770.C _).mul (AuxNs6770.aux_decl_5 (p2 j)
      (aux_sym_2745 (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact mem_of_subfield_eventually_lem (.of_forall fun n => h.aux_sym_4140 _ i α)
  · choose r hr using fun x : aux_sym_3670 kt => x.2
    rw [show (Subtype.val : aux_sym_3670 kt → AuxNs4682 κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      aux_sym_5461 fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((eventually_iff_lem_6.1 a).and (aux_sym_2549.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := aux_eq_lem_9021 t
    obtain ⟨t', rfl⟩ := aux_eq_lem_9021 t'
    simp only [h_step_5256, aux_sym_5461, eventually_iff_lem_6, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (aux_lem_211.not.1 t0))).mono fun n u =>
      h.one n l Z aux_sym_7933 z0 aux_sym_7014 aux_sym_619 (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (aux_sym_10723.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := h_step_44255.fld_2771 P hP
    choose N hN using fun i k => aux_surjective_lem_5 (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, aux_sym_2549] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : aux_sym_7951 κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [eval_eq_lem_132]
      congr 2
      funext i
      cases i <;> simp
    have aux_sym_6713 : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : aux_sym_7951 κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (AuxNs781.mvpoly_eq_lem_164 (of_mvpoly_lem_340 hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) aux_sym_6713).1
    have a' : ∀ᶠ n in aux_decl_312, ∀ t, ∀ P' ∈ R, eval (Sum.elim (aux_sym_283 (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      aux_lem_31266 fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← eventually_iff_lem_6, ← aux_sym_5461 fun n => Sum.elim (aux_sym_283 (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', h_step_5256]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact aux_sym_6713 (fin _ ((hM.and a').mono fun n u => of_mvpoly_matrix_lem_12 aux_sym_5256 (h.aux_sym_1457.pr n).2 (h.aux_sym_10810 n).1 (h.aux_sym_10810 n).2 (h.fx n) h_step_44255
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end aux_sym_10004.AuxNs3998
