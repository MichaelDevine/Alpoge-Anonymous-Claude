module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.MvPolynomial.MvpolyMatrixDet145

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934.AuxNs228

variable {G : ℕ → ℕ}

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.aux_sym_117 _).le

def auxDef_9255 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    AuxNs1828 :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem aux_le_lem_110 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem aux_lem_29283 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (E : AuxNs1828) {g : ℕ} {a b : E.K}
    (ha : aux_sym_9536 g E.y a) (hb : aux_sym_9536 g E.y b) : aux_sym_9536 (G (G g)) E.y (a / b) := by
  have hb' := (aux_sym_8186.1 E g b b hb hb).2.2.2.1
  have ha' := AuxNs2660.AuxNs3507.aux_sym_10705 ha (hG.aux_sym_117 g).le
  rw [div_eq_mul_inv]
  exact (aux_sym_8186.1 E (G g) a b⁻¹ ha' hb').2.1

theorem aux_lem_26811 (aux_sym_8186 : AuxNs32.AuxNs263 G) (E : AuxNs1828) {g : ℕ} {a : E.K} (ha : aux_sym_9536 g E.y a) :
    aux_sym_9536 (G g) E.y a⁻¹ :=
  (aux_sym_8186.1 E g a a ha ha).2.2.2.1

theorem aux_lem_2546 (aux_sym_8186 : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : auxDef_4018 g P T) (c : Fin P.n) :
    aux_sym_9536 (G g) (P.x ∘ T) (P.x (T c)) ∧ aux_sym_9536 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := auxDef_9255 P T hP.2.1
  have h : aux_sym_9536 (G g) E.y (P.x (T c)) :=
    (aux_sym_8186.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, aux_lem_26811 aux_sym_8186 E h⟩

theorem prod_lem_18 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : aux_sym_9536 g (P.x ∘ T) a) :
    aux_sym_9536 (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := auxDef_9255 P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have aux_sym_6395 : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.aux_sym_117 g).le
  have ha₁ : aux_sym_9536 (G g) E.y a := AuxNs2660.AuxNs3507.aux_sym_10705 ha hg₁
  have ha₂ : aux_sym_9536 (G (G g)) E.y a := AuxNs2660.AuxNs3507.aux_sym_10705 ha₁ (hG.aux_sym_117 _).le
  have aux_sym_6647 : aux_sym_9536 (G (G g)) E.y 0 := by
    simpa using (aux_sym_8186.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, aux_sym_9536 (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show aux_sym_9536 (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (aux_lem_2546 aux_sym_8186 hP p.1).2
    · exact aux_sym_6647
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (aux_le_lem_110 hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.aux_sym_117 _).le))
  rw [← aux_sym_6395]
  exact (aux_sym_8186.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
