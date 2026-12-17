import Proofs.MvPolynomial.MvpolyMatrixIdeal35
import Proofs.General.AuxLemmas1497

set_option autoImplicit false

noncomputable section
namespace AuxNs893.P
open aux_sym_9078 aux_sym_2832 Matrix Complex MvPolynomial
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht aux_sym_638 complexDef_631 auxDef_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] aux_sym_3620.E
variable {g r M R : ℕ}

structure aux_sym_10496 : Prop where
  G : AuxStruct184
  l : aux_sym_3875
  rk : aux_sym_8642
  aux_sym_9404 : aux_sym_7922
  aux_sym_10135 : auxDef_9635
  h0 : auxDef_6
  good : auxDef_9242
  alg : ∀ g M, AuxNs34 9 g M → ∀ r 𝔲 (D : AuxNs462 g r M 𝔲), D.aux_sym_9507
  pair : ∀ g M, AuxNs34 9 g M → ∀ r (𝔮 𝔟 h_step_15204 : Lie (g + r)) aux_sym_2540 (a a' : aux_sym_3628 (g + r)), AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 → aux_sym_2832.aux_sym_7570 𝔮 a →
    a' ∈ aux_sym_2832.aux_sym_179 𝔟 a → aux_sym_2832.aux_sym_7570 h_step_15204 a' → ∀ 𝔲 (D : AuxNs462 g r M 𝔲) (D₁ : AuxNs462 g r M aux_sym_2540), aux_decl_215 g 𝔲 ≤ 𝔟 → subfieldComplexDef_11 F.aux_sym_4014 (D.θ a) (D₁.θ a')

theorem aux_lem_9220 {R' : ℕ} (h : aux_sym_9622 g r M R) (l : R ≤ R') : aux_sym_9622 g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem aux_lem_3443 {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} {R' : ℕ} (h : AuxNs2627 D R) (l : R ≤ R') : AuxNs2627 D R' :=
  ⟨aux_lem_9220 h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem aux_le_lem_2319 {k : ℕ} (lv : AuxNs34 k g M) (h : aux_sym_9622 g r M R) : aux_sym_6058 R ∧ M ≤ R :=
  ⟨((AuxNs34.aux_sym_7269 g).E k).mono (lv.le.trans ((aux_sym_3620.aux_le_lem_6896 95 M).trans h.1)), (aux_sym_3620.aux_le_lem_6896 95 M).trans h.1⟩

theorem card_lem_145 (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (aux_sym_3063 g r M)) := by
  have a : Le 0 R r := Le.aux_decl_256 (by omega)
  have b : Le 0 R g := Le.aux_decl_256 (by omega)
  refine Le.aux_sym_224 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.aux_sym_373).mono.mul ((Le.aux_decl_256 h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem eq_of_mvpoly_ring_hom_lem_47 (G : AuxStruct184) {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (al : D.aux_sym_9507) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : AuxNs2430 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (aux_sym_9820 M) = aux_sym_9820 M) {p p' : aux_sym_3628 (g + r)} (c : F.AuxNs39 (aux_sym_10858 g r) D.θ σ p p') (m : p ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a)
    (aux_sym_9867 : ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) p) : D.aux_sym_3558 (D.aux_sym_251 p') = D.aux_sym_3558 (D.aux_sym_251 p) ∧ p' ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a ∧
      ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) p' ∧ aux_sym_638 (D.θ p') = fun i => σ (aux_sym_638 (D.θ p) i) := by
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := ((G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨aux_sym_725, aux_sym_5151⟩ := (aux_sym_4350 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((of_mvpoly_subfield_lem_4 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).aux_decl_184 subset_rfl)
  exact ⟨aux_sym_7167, aux_sym_725.1 m, fun k => aux_sym_9867 (aux_sym_5151 k), (eq_of_complex_lem_200 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem aux_sym_9569 {U e : ℕ} {y X : ℝ} (hU : aux_sym_6058 U) (hX : 2 ≤ X) (aux_sym_3129 : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ aux_sym_3129 h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem aux_le_lem_3820 {U : ℕ} (hU : aux_sym_6058 U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact aux_sym_373 hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def AuxNs4199 (g r M s : ℕ) : Prop := ∀ 𝔲 (D : AuxNs462 g r M 𝔲) R, AuxNs2627 D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), AuxNs2430 R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a, 0 ≤ t →
    aux_sym_5258 a t → aux_sym_235 (Sum.elim a (aux_sym_638 (D.θ p))) d → ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) p → D.aux_sym_3558 (D.aux_sym_251 p) < s →
    aux_sym_5258 (aux_sym_638 (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem aux_sym_302 (H : aux_sym_10496) (aux_sym_1573 : AuxNs4987) (iso : auxDef_388) (aux_sym_6174 : mvpolyComplexFinsetDef_9) (aux_sym_4329 : auxDef_10423) (aux_sym_9958 : auxDef_2530) (h_step_8831 : mvpolyComplexAevalDef_10) (lv : AuxNs34 9 g M) {s : ℕ}
    (ih : AuxNs4199 g r M s) : AuxNs4199 g r M (s + 1) := by
  intro 𝔲 D R aux_sym_1480 μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg aux_sym_9867 sd
  obtain ⟨aux_sym_7269, aux_sym_2561⟩ := aux_le_lem_2319 lv aux_sym_1480.1
  have h_step_39146 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M h_step_39146).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have aux_sym_5471 : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, aux_sym_3620.aux_eq_lem_9873]
    exact aux_sym_3620.aux_le_lem_9176 (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (aux_sym_3620.aux_le_lem_6896 190 _).trans_eq hb.symm
  have aux_sym_7933 : E 350 R ≤ b := (aux_sym_3620.aux_le_lem_6896 _ _).trans l1
  have lR : R ≤ b := (aux_sym_3620.aux_le_lem_6896 _ _).trans aux_sym_7933
  have aux_sym_1749 := aux_sym_7269.mono lR
  have aux_sym_5034 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (aux_sym_3620.aux_sym_8093 _ h).trans_eq hU.symm
  have h_step_5063 : b ≤ U := aux_sym_5034 (aux_sym_3620.aux_le_lem_6896 _ _)
  have h_step_26271 : (b : ℝ) ≤ U := Nat.cast_le.2 h_step_5063
  have h_step_22266 := aux_sym_1749.mono h_step_5063
  have aux_sym_8753 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) h_step_22266
  rcases aux_sym_4329 g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R aux_sym_1480 μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (aux_lem_26564 H.h0 (dg.aux_decl_157 le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (sum_lem_103 H.h0 dg) aux_sym_9867 with
    h | ⟨σ, p', 𝔫, s1, s2, aux_sym_4629, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩
  · refine fun i => (((aux_le_lem_3008 H.h0 h).2.1 (.inr i)).trans (aux_le_lem_3820 h_step_22266 aux_sym_5471 ?_)).trans fin
    exact (aux_sym_9569 h_step_22266 aux_sym_5471 (by positivity) (by nlinarith) (aux_sym_7933.trans h_step_5063)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, h_step_3822⟩ := eq_of_mvpoly_ring_hom_lem_47 H.G (al 𝔲 D) h𝒢 s1 s2 aux_sym_4629 hp aux_sym_9867
  have aux_sym_1464 : aux_sym_235 (Sum.elim a (aux_sym_638 (D.θ p'))) d := (dg.map σ).aux_decl_157 le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [h_step_3822]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, h_step_15204, aux_sym_2540, D₁, γ, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922, h_step_35026⟩ := aux_sym_9958 g M h_step_39146 r _ (aux_lem_9220 aux_sym_1480.1 (aux_sym_3620.aux_le_lem_6896 _ _)) 𝔲 𝔫 p' n1 aux_sym_6544 aux_sym_9878
  obtain ⟨q, w, aux_sym_6480, -⟩ := aux_sym_9620.ex p' aux_sym_1323
  obtain ⟨ν, hν, ρ, 𝒬, aux_sym_6641, aux_sym_4129, h_step_1943⟩ := h_step_8831 g M lv r _ aux_sym_4065.1 𝔮 𝔟 h_step_15204 aux_sym_2540 γ p' aux_sym_9620 aux_sym_1323 aux_sym_3922 h_step_35026
  rw [← hb] at hν aux_sym_6641 aux_sym_4129
  obtain ⟨h_step_16186, aux_sym_5470, -⟩ := aux_le_lem_3008 H.h0 aux_sym_4129
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_196 H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = aux_sym_7288.aux_sym_9820 M by rw [aux_sym_7288.aux_sym_9820]; push_cast; rfl] at aux_sym_7014 aux_sym_619
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, aux_sym_3994, aux_sym_5928⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = aux_sym_7288.aux_sym_9820 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (aux_sym_7288.aux_sym_9820 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (aux_sym_7288.aux_sym_9820 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.aux_sym_9404 g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' aux_sym_1323.1).2 none
  obtain ⟨c', hc'⟩ := (off q aux_sym_6480.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.aux_sym_82 aux_sym_1323.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.aux_sym_82 aux_sym_6480.1)
  have nb : aux_sym_2832.aux_sym_5787 𝔟 p' := (((H.l.fld_1691 g r).2.2 p' aux_sym_1323.1).2.2.2.1 𝔟 fun A h => aux_sym_1323.2.1 A (aux_sym_9620.le.1 h)).2
    ((aux_sym_1323.aux_le_lem_7911 H.l).trans aux_sym_9620.le.2.1)
  have full := aux_le_lem_9442 H.l nb ((((H.l.fld_1691 g r).2.2 p' aux_sym_1323.1).2.2.2.2.2 𝔲 D.symm).1.aux_sym_9307 H.l) (aux_sym_4257.subset.trans aux_sym_1186)
  have pos := (aux_le_lem_9442 H.l n1 nb aux_sym_4257.superset).trans (aux_le_lem_2017 inf_le_right p')
  have aux_sym_6150 : Le 0 b b := Le.aux_decl_256 le_rfl
  have f1 := aux_lem_3443 aux_sym_1480 lR
  have f2 := aux_lem_3443 aux_sym_4065 l1
  have aux_sym_9087 : 4 * b ≤ E 1 b := aux_sym_3620.aux_sym_10407 aux_sym_1749 (Le.mul Le.aux_sym_373 aux_sym_6150).mono
  have h_step_21350 : 65536 ≤ b := aux_sym_1749
  have n0 := f1.2.1
  have h_step_50395 := f2.2.1
  have aux_sym_4128 : Fintype.card (aux_sym_3063 g r M ⊕ aux_sym_3063 g r M) + b ≤ E 1 b := by
    have k := card_lem_145 (aux_sym_2561.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact aux_sym_3620.aux_sym_10407 aux_sym_1749 ((k.add k).add (Le.aux_decl_256 le_rfl)).mono
  let S : AuxNs2746 g r M (E 1 b) :=
    { 𝔲 := 𝔲, aux_sym_2540 := aux_sym_2540, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, h_step_15204 := h_step_15204, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (aux_sym_6174 g M h_step_39146 r R aux_sym_1480.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := aux_sym_3620.aux_sym_8093 1 ((aux_sym_3620.aux_le_lem_9176 (by norm_num) R).trans aux_sym_7933)
        ⟨of_mvpoly_lem_48 (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      aux_sym_7125 := fun T h => ⟨(((H.aux_sym_10135 g r M _ _ go 𝔲 D).2.1 F.aux_sym_4014).2.2 T h).2.2.1 inferInstance,
        (((H.aux_sym_10135 g r M _ _ go aux_sym_2540 D₁).2.1 F.aux_sym_4014).2.2 T h).2.2.1 inferInstance⟩
      aux_sym_7136 := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' aux_sym_9620 x y z 𝔲 D D₁ aux_sym_1492
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := aux_sym_9620, hu := aux_sym_1492, hp := aux_sym_1323, hq := aux_sym_6480, aux_sym_9366 := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨of_mvpoly_lem_48 (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      aux_sym_4563 := aux_sym_6641, pair := h_step_1943
      alg := aux_sym_5928 (· ∈ F.aux_sym_4014) (fun j => dg.aux_sym_299 (.inl j)) h_step_16186.aux_sym_299 (aux_sym_7014.aux_sym_299 ())
      aux_sym_9820 := aux_sym_3994, mem := aux_sym_4350, aux_sym_9867 := aux_sym_725, ne := ⟨hc, hc', hi, hi'⟩ }
  have h_step_33566 := aux_sym_1749.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have aux_sym_10146 : ∀ n ≤ b, Fintype.card ((aux_sym_3063 g r M ⊕ aux_sym_3063 g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : aux_sym_235 (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((aux_sym_1464.elim h_step_16186).elim aux_sym_7014).aux_decl_157 le_rfl fun k h => by
    rintro (j | j)
    exacts [aux_sym_5928 (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have aux_sym_6595 : E 4 (E 1 b) = E 5 b := aux_sym_3620.aux_eq_lem_9873 4 1 b
  have D2 : aux_sym_235 (Sum.elim a' S.y') (U * d) := (aux_le_lem_3008 H.h0 (iso _ _ _ _ h_step_33566 c1 (aux_sym_10146 _ h_step_50395)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (sum_lem_103 H.h0 D1)
    fun I hI aux_sym_2745 j => S.aux_mem_lem_109 (fun j => D1.aux_sym_299 (.inr j)) hI aux_sym_2745 j)).1.aux_decl_157 (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := aux_sym_5034 (aux_sym_3620.aux_sym_302 aux_sym_1749 (Le.mono (j := 5) (Le.mul (Le.aux_decl_256 le_rfl)
        (Le.mul (Le.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 5 b)) (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 5 (aux_sym_2561.trans lR))) Le.aux_sym_373))))))
      rw [aux_sym_6595]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : aux_sym_5258 a' (t + U) := aux_sym_5928 (aux_sym_260 · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (aux_sym_5470 j).trans (by linarith)) (by rw [aux_sym_619]; linarith)
  have H2 := ih aux_sym_2540 D₁ (E 3 (E 1 b)) (aux_lem_3443 f2 (aux_sym_3620.aux_sym_8093 3 (aux_sym_3620.aux_le_lem_6896 1 b))) m' (aux_sym_3620.aux_sym_8093 3 (by omega)) (S.aux_sym_359 _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨aux_sym_6480.1, fun _ h => h.2⟩ (by linarith) H1 (D2.aux_decl_157 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (eq_of_complex_lem_200 (aux_lem_28525 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift aux_sym_1573 h_step_33566 c2 (aux_sym_10146 _ n0)) (by
      have m1 := (H.l.fld_1646 g r _ _ _ _ _ _ _ aux_sym_9620 aux_sym_1492 aux_sym_1323 w aux_sym_6480).1
      have aux_sym_1112 := AuxNs462.finrank_eq_lem_9 H.l (al 𝔲 D) aux_sym_1323.1
      have aux_sym_9946 := AuxNs462.finrank_eq_lem_9 H.l (al aux_sym_2540 D₁) aux_sym_6480.1
      omega)
  have aux_sym_5587 : aux_sym_5258 (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (aux_sym_9569 h_step_22266 aux_sym_5471 (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (aux_sym_9569 h_step_22266 aux_sym_5471 (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, aux_sym_3620.aux_eq_lem_9873 3]
      exact aux_sym_3620.aux_le_lem_7464 _ (aux_sym_3620.aux_le_lem_9176 (by norm_num) b)
  obtain ⟨aux_sym_10729, aux_sym_7296, -⟩ := aux_le_lem_3008 H.h0 (iso _ _ _ _ h_step_33566 c2 (aux_sym_10146 _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (aux_lem_26564 H.h0 D2 aux_sym_5587 (by positivity) (aux_sym_5034 (aux_sym_3620.up c2))) fun I hI aux_sym_2745 j => S.aux_mem_lem_530 hI aux_sym_2745 j)
  have aux_sym_1455 := aux_lem_25812 H.h0 (x := S.y) (aux_sym_10729.aux_decl_157 le_rfl fun k h j => h (.inr j)) fun j => aux_sym_7296 (.inr j)
  rw [show aux_sym_638 S.y = _ from (eq_of_complex_lem_200 (aux_lem_28525 hi)).trans h_step_3822, aux_sym_6595] at aux_sym_1455
  have aux_sym_8197 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (aux_sym_5034 (aux_sym_3620.up le_rfl))
  exact fun j => ((eq_of_ring_hom_complex_lem_8 H.h0 σ _).ge.trans (aux_sym_373 h_step_22266 aux_sym_5471 ((aux_sym_1455 j).trans (by gcongr)))).trans fin

end AuxNs893.P
