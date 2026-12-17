module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 AuxNs41
open scoped Nat

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem aux_lem_30828 {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : aux_sym_270 g A) : aux_sym_270 g' A :=
  ⟨hA.1.trans h, fun m i => aux_sym_6714 h (hA.2 m i)⟩

theorem AuxNs1578.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : AuxNs1578 w g ta tb D)
    (h : g ≤ g') : AuxNs1578 w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨aux_lem_30828 h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.aux_sym_7001 k).1, (hD.aux_sym_7001 k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.fld_442 l).1, (hD.fld_442 l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem aux_lem_22102 {E : AuxNs1828} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.AuxStruct302 s y) (hw : E.AuxStruct302 s w) : E.AuxStruct302 (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, aux_sym_6714 (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, aux_sym_6714 (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def subringDef_20 (N : ℕ) (i : ι) : subringDef_8 N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem aeval_eq_of_mvpoly_lem_87 (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (subringDef_20 w N) P : subringDef_8 N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (subringDef_20 w N) (subringDef_8 N w).subtype.toIntAlgHom) P

theorem aux_lem_3889 (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : subringDef_8 N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem aux_lem_14235 (hN : N ≠ 0) : mvpolyAevalDef_93 N (subringDef_20 w N) := by
  have key : ∀ b ∈ subringDef_8 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [aeval_eq_of_mvpoly_lem_87, ← hP]; simp)⟩

end Away

theorem aux_le_lem_1703 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.aux_sym_117 g).trans_le (hG.1 h)
  exact hG.aux_sym_351 (two_mul g ▸ hG.aux_sym_266 h h) h₁

theorem aux_lem_6925 (aux_sym_5181 : mvpolyMatrixIdealDef_6) (hrel : mvpolyIdealRingHomDef_35)
    (hcomp : mvpolyMatrixDef_14) (hgen : mvpolyMatrixSubmoduleDef_2) (h_step_835 : mvpolyMatrixDef_9)
    {G G' : ℕ → ℕ} (h_step_40805 : AuxNs156 1 G G') (h_step_21614 : mvpolyMatrixIdealDef G) (hR : AuxNs110 G) :
    idealLocalizationRingHomDef_6 G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := h_step_40805.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.aux_sym_3857 (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.aux_sym_2861 (x := x) (hy.2.1.trans (hG.aux_sym_582 _ _))
      (hG.aux_sym_3857 (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.aux_sym_3857 (by omega) le_rfl).trans (h_step_40805.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : subringDef_8 N w) := fun h =>
    aux_lem_3889 w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.aux_sym_3857 (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have h_step_3933 := aux_lem_3889 w hN dvd_rfl
  have hB := aux_lem_14235 w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.aux_le_lem_6 (hG.aux_sym_266 (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, h_step_15535⟩ := hR E (s + s) _ _ (aux_lem_22102 hy hw)
  obtain ⟨h, hh, h_step_6897⟩ := hR E s _ w hw
  have aux_sym_2510 : 𝔞 = Ideal.span (Set.range fun j => aux_sym_9076 c (subringDef_20 w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (subringDef_20 w N) y f hB h_step_3933
      (hunit ((hle hs₂ (by omega)).trans (hG.aux_sym_117 _).le)) (fun j => (hf j).1) h_step_15535
  obtain ⟨n, aux_sym_6077, D, hD, h_step_9985⟩ := hgen c ι _ (subringDef_20 w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v aux_sym_6589 d l _ => by
      unfold mvpolyDef_212
      split_ifs
      exacts [hhom _ (aux_sym_6589 l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.aux_sym_266 (hs₂.trans' (hG.aux_sym_117 (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => aux_sym_6714 (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, aux_sym_2510,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, h_step_50472, hdiff, hex, hP⟩ := h_step_835 c (subringDef_8 N w) (Fintype.card c)
    (fun j _ _ ta tb D => AuxNs1578 (subringDef_20 w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := aux_sym_5181 G h_step_21614 c ι _ _ N (G s)! (x j) a b (subringDef_20 w N) h A
        hB h_step_3933 (hunit ((hle hs₁ (by omega)).trans (hG.aux_sym_117 _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [aeval_eq_of_mvpoly_lem_87]; exact (hh i).1),
          aux_sym_6714 (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => h_step_6897 F (by
          rw [RingHom.mem_ker, ← aeval_eq_of_mvpoly_lem_87 w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, aux_sym_6077, D', hD', h_step_55543⟩ := hgen c ι _ (subringDef_20 w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (aux_sym_9076 c (subringDef_20 w N))).mulVecLin) A'
        (fun l => ⟨(hD.fld_442 l).1,
          (hD.fld_442 l).2.trans (Int.ofNat_le.mpr (hG.aux_sym_117 _).le)⟩)
        (fun v aux_sym_6589 d => hcomp c _ _ _ ta tb _ hD.homogeneous v aux_sym_6589 d) hA' hiff
      exact ⟨n, aux_sym_6077, D', hD'.mono (aux_le_lem_1703 hG (hG.aux_le_lem_6 le_rfl)), h_step_55543⟩)
    1 n _ aux_sym_6077 D (hD.mono (aux_le_lem_1703 hG le_rfl))
  refine aux_lem_25434 _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, h_step_50472, fun v => ?_⟩
    (fun j hj => of_matrix_lem_102 (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).aux_sym_7001 l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.aux_sym_117 _).trans_le ((hG.aux_sym_3857 (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (h_step_9985 _).mpr ⟨_, rfl⟩ _ trivial
  · intro aux_sym_6589
    obtain ⟨z, hz⟩ := (h_step_9985 (v ∘ Fin.cast h₀.symm)).mp fun k _ => aux_sym_6589 _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs3439
