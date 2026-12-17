module
public import Proofs.NumberField.NumberFieldMvpolyCard6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem aux_le_lem_22 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : aux_sym_388 e Q)
    (he : e ≤ e') : aux_sym_388 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : aux_sym_9536 e y a) (he : e ≤ e') : aux_sym_9536 e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, hz⟩

private theorem aux_sym_413 {σ : Type} (e : ℕ) : aux_sym_388 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem aux_lem_4335 (hS : AuxNs32.AuxNs263 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : aux_sym_9536 e (P.x ∘ T) a) (hb : aux_sym_9536 e (P.x ∘ T) b) :
    aux_sym_9536 (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (auxDef_3148 P T hind) e a b ha hb).2.1

private theorem aux_lem_26811 (hS : AuxNs32.AuxNs263 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : aux_sym_9536 e (P.x ∘ T) a) : aux_sym_9536 (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (auxDef_3148 P T hind) e a a ha ha).2.2.2.1

private theorem aux_lem_27905 (hS : AuxNs32.AuxNs263 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : aux_sym_9536 e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    aux_sym_9536 (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (auxDef_3148 P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem prod_eq_lem_104 (hD : aux_sym_8946.auxDef_5423 P T) :
    P.aux_sym_10671 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.aux_sym_1508 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.aux_sym_10671, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem aeval_lem_4 (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hP : auxDef_4018 g P T)
    (hD : aux_sym_8946.auxDef_5423 P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, AuxNs6360 g P.x (u l)) :
    (∀ b, aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.x b) ∧ aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, aux_sym_9536 (G^[6] g) (P.x ∘ T) (u l) ∧ aux_sym_9536 (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.aux_sym_10671 (u ∘ I)) ∧
      aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.aux_sym_10671 (u ∘ I))⁻¹ ∧
      aux_sym_9536 (G^[6] g) (P.x ∘ T) (P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I))) ∧
    ∀ j b, aux_sym_9536 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      aux_sym_9536 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h_step_40366 : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := aux_le_lem_22 hG g
  have h1 : G g ≤ G^[2] g := aux_le_lem_22 hG _
  have h2 : G^[2] g ≤ G^[3] g := aux_le_lem_22 hG _
  have h3 : G^[3] g ≤ G^[4] g := aux_le_lem_22 hG _
  have h4 : G^[4] g ≤ G^[5] g := aux_le_lem_22 hG _
  have h5 : G^[5] g ≤ G^[6] g := aux_le_lem_22 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, aux_sym_9536 (G g) (P.x ∘ T) (P.x b) := fun b => aux_sym_10705 (hx b) h0
  have hxi : ∀ b, aux_sym_9536 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => aux_lem_26811 hS hind (hx b)
  have aux_sym_8683 : ∀ i b, aux_sym_9536 (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact aux_lem_4335 hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, aux_sym_9536 (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (auxDef_3148 P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, aux_sym_9536 (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => aux_lem_26811 hS hind (hu1 l)
  have aux_sym_9871 :
      ∀ j, (auxDef_3148 P T hind).AuxStruct302 (G g) (fun i => P.aux_sym_1508 j ((auxDef_3148 P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change aux_sym_9536 (G g) (P.x ∘ T) (P.aux_sym_1508 j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using aux_lem_27905 hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using aux_lem_27905 hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, aux_sym_9536 (G^[2] g) (P.x ∘ T) (P.aux_sym_1508 j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (auxDef_3148 P T hind) (G g) (P.aux_sym_1508 j) (u l) (aux_sym_9871 j) (hu1 l)
  have h_step_1308 : ∀ (I : Fin P.n → Fin t) i j,
      aux_sym_9536 (G^[3] g) (P.x ∘ T) (P.aux_sym_1508 j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact aux_lem_4335 hS hind (hdu j _) (hui _)
  have h_step_4656 : ∀ I : Fin P.n → Fin t, aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 (u ∘ I)) :=
    fun I => (hS.2.1 (auxDef_3148 P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => h_step_1308 I i j)
  have h_step_45648 : ∀ I : Fin P.n → Fin t, aux_sym_9536 (G^[5] g) (P.x ∘ T) (P.aux_sym_10671 (u ∘ I))⁻¹ :=
    fun I => aux_lem_26811 hS hind (h_step_4656 I)
  have aux_sym_4336 : ∀ j b, aux_sym_9536 (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (auxDef_3148 P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => aux_sym_8683 i b)
      ⟨P.g j, 1, aux_sym_6714 (hg j) (by omega), aux_sym_413 _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have h_step_6708 : ∀ j b, aux_sym_9536 (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => aux_lem_26811 hS hind (aux_sym_4336 j b)
  refine ⟨fun b => ⟨aux_sym_10705 (hx b) (by omega), aux_sym_10705 (hxi b) (by omega)⟩,
    fun i b => aux_sym_10705 (aux_sym_8683 i b) (by omega),
    fun l => ⟨aux_sym_10705 (hu1 l) (by omega), aux_sym_10705 (hui l) (by omega)⟩,
    fun I I' => ⟨aux_sym_10705 (h_step_4656 I) (by omega), aux_sym_10705 (h_step_45648 I) (by omega), ?_⟩,
    fun j b => ⟨aux_sym_10705 (aux_sym_4336 j b) (by omega),
      aux_sym_10705 (h_step_6708 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact aux_lem_4335 hS hind (aux_sym_10705 (h_step_4656 I') h4) (h_step_45648 I)

end aux_sym_5167.AuxNs890.AuxNs1452
