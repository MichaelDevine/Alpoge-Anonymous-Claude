module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs4747

private theorem sum_le_lem_198 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem aux_le_lem_8643 {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((sum_le_lem_198 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hR : AuxNs32.aux_sym_309 G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : AuxNs6548 d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (h_step_5169 : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, aux_sym_9536 d y (x l)) :
    aux_sym_9536 (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, h_step_5169 α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have aux_sym_1515 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have h_step_12338 : ∀ α ∈ c.support,
      aux_sym_388 (1 + m * d) (X (Sum.inr ⟨c.coeff α, h_step_5169 α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (mvpoly_lem_226 (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, h_step_5169 α⟩)).mul
      (aux_sym_388.aux_decl_100 (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (mvpoly_lem_247 _ _).mono (((sum_le_lem_198 _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : aux_sym_388 (1 + m * d + c.support.card) A₀ := aux_sym_388.aux_sym_39 _ _ h_step_12338
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := aux_le_lem_8643 c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.aux_sym_117 d
  have h2 : m ≤ G^[1] d := hm.trans (hG.aux_sym_582 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.aux_sym_32 h1 h2
  have h4 : m * d ≤ G^[2] d := hG.aux_sym_351 h2 (hG.aux_sym_582 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.aux_sym_266 h3 h4
  have aux_sym_10106 : 1 ≤ G^[3] d := by have := hG.aux_le_lem_9459 3 d; omega
  have h_step_21241 : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.aux_sym_266 h5 aux_sym_10106
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, aux_sym_9536 (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.aux_sym_582 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.aux_sym_582 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : AuxNs6360 (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, aux_sym_413 _, by simp, by rw [map_one, one_mul, aux_sym_1515]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end AuxNs4747

open AuxNs4747 in
theorem aux_lem_8083 : auxDef_6493 := by
  intro G G' aux_sym_5952 hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b h_step_30773 aux_sym_4921 h_step_20871 hbs h_step_21396
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hR : AuxNs32.aux_sym_309 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨aux_sym_3389, aux_sym_989⟩ : ∃ aux_sym_3389, aeval w (q aux_sym_3389) ≠ 0 := by
    by_contra h
    push_neg at h
    exact aux_sym_4921.aux_sym_356 (by ext l; simpa using h l)
  have hqW : aeval W (q aux_sym_3389) ≠ 0 := fun h => aux_sym_989 (hgen.1 _ h)
  have h_step_12211 : ξ aux_sym_3389 ≠ 0 := AuxNs3590.AuxStruct13.AuxNs3351.aux_sym_356 (E := S.E) h_step_21396 hP.2.1 aux_sym_4921 aux_sym_989
  obtain ⟨aux_sym_444, h_step_26704⟩ : ∃ aux_sym_444 : Fin (S.r + 1) → K, aux_sym_444 = (ξ aux_sym_3389)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', aux_sym_600⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q aux_sym_3389))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q aux_sym_3389))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have h_step_54391 : P.AuxNs346 aux_sym_444 := h_step_26704 ▸ hP.2.1.smul (inv_ne_zero h_step_12211)
  have h_step_16539 : η.AuxNs346 η' := by
    rw [aux_sym_600]
    exact h_step_30773.smul (inv_ne_zero hqW)
  have hyy' : y.AuxNs346 y' := by
    rw [hy']
    exact aux_sym_4921.smul (inv_ne_zero aux_sym_989)
  have h_step_10722 : aux_sym_444 aux_sym_3389 = 1 := by rw [h_step_26704, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_step_12211]
  have h_step_28327 : η' aux_sym_3389 = 1 := by rw [aux_sym_600]; exact inv_mul_cancel₀ hqW
  have h_step_37032 : y' aux_sym_3389 = 1 := by rw [hy']; exact inv_mul_cancel₀ aux_sym_989
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.aux_iff_lem_1309 _).1 hP.2.2.1
  have h_step_46454 : ∀ l, aux_sym_9536 (G g) (fun t : T => ξ t) (aux_sym_444 l) := by
    intro l
    have := AuxNs1802.aux_lem_29283 hR hyT ξ hP.2.2.2 (a := X l) (b := X aux_sym_3389) ((mvpoly_lem_226 l).mono hg1)
      ((mvpoly_lem_226 aux_sym_3389).mono hg1) (by simpa using h_step_12211)
    simpa [h_step_26704, div_eq_inv_mul] using this
  have h_step_13241 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.aux_sym_266 (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using h_step_13241)
    simpa using this
  obtain ⟨V, s, hV, -, h_step_7036, h_step_26491⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) aux_sym_444 hcard hP.2.2.1 h_step_46454
  have aux_sym_3988 : ∀ c ∈ s, aeval y' c = 0 :=
    (h_step_26491 S.E y').2 ((AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 (E := S.E) h_step_54391 hyy' h_step_10722 h_step_37032).1 h_step_21396)
  refine (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 (E := S.E) h_step_54391 h_step_16539 h_step_10722 h_step_28327).2 ((h_step_26491 Ω η').1 fun c hc => ?_)
  have h_step_54597 : AlgebraicIndependent ℚ fun t : T' => W t := (S.aux_iff_lem_1309 _).1 hind
  obtain ⟨u, -, aux_sym_1520⟩ := h_step_20871.aux_lem_11091 h_step_16539
  have h_step_11506 : u * b aux_sym_3389 = 1 := by
    have := congrFun aux_sym_1520 aux_sym_3389
    rw [h_step_28327, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h_step_55777 : b aux_sym_3389 ≠ 0 := right_ne_zero_of_mul_eq_one h_step_11506
  have h_step_55175 : ∀ l, aux_sym_9536 (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := AuxNs1802.aux_lem_29283 hR h_step_54597 b hbs (a := X l) (b := X aux_sym_3389) ((mvpoly_lem_226 l).mono hg1)
      ((mvpoly_lem_226 aux_sym_3389).mono hg1) (by simpa using h_step_55777)
    rw [congrFun aux_sym_1520 l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left h_step_11506, ← div_eq_inv_mul]
    simpa using this.mono (hG.aux_sym_582 1 (G g))
  have hsize := aeval_of_mvpoly_lem_77 hG hR h_step_54597 (d := G^[2] g) (hr.trans (hG.aux_sym_582 2 g))
    (V := V) hV c (h_step_7036 c hc).1 (h_step_7036 c hc).2 η' h_step_55175
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.aux_le_lem_5661 (by have := hG.aux_le_lem_9459 99 g; omega)).trans (by simpa using aux_sym_5952.2 g)
  have aux_sym_398 : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := aeval_ne_zero_of_mvpoly_lem_5 (E := S.E) (hgen.1.option_aeval_of_mvpoly_lem_11 (q aux_sym_3389) aux_sym_989)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [aux_sym_398, ← aux_sym_600]; exact hsize) (by rw [aux_sym_398, ← aux_sym_600]; exact h0)
  exact key (by rw [aux_sym_398, ← hy']; exact aux_sym_3988 c hc)

end AuxNs3019.AuxNs3294
