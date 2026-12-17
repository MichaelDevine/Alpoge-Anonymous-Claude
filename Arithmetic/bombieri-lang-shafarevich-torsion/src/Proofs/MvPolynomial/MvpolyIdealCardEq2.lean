import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixDet40
import Proofs.MvPolynomial.MvpolyFinsetCardEqZero
set_option autoImplicit false

namespace AuxNs6005.AuxNs4929
end AuxNs6005.AuxNs4929
namespace AuxNs3345.AuxNs4929
open AuxNs6005 AuxNs6005.AuxNs4929
variable [AuxNs51]
open MvPolynomial AuxNs3345.M AuxNs3482
open AuxNs3482.C (aux_sym_7649 auxDef_1846 AuxNs3009 aux_sym_360)
open AuxNs3482.C.AuxNs1804 (aux_sym_68 aux_sym_3724)
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.AuxStruct153 α τ}

theorem aux_decl_984 {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem aux_sym_9322 (h : aux_sym_360 a p) (w : τ → α) : auxDef_1846 (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  aux_sym_3724.iff (fun Ω _ c => by rw [aux_decl_984, C_eq_zero]; rfl) (aux_sym_3724.zero (aux_sym_68.bind h fun t => aux_sym_68.par (τ := Empty) (w t)))
theorem aux_sym_9054 (h : aux_sym_360 a p) (w : τ → α) : auxDef_1846 (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  aux_sym_3724.iff (fun Ω _ c => by simp only [aux_decl_984, eval_C, exists_const]; rfl) (aux_sym_3724.ne (aux_sym_68.bind h fun t => aux_sym_68.par (τ := Empty) (w t)))
theorem aux_sym_6549 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem aux_sym_3308 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ aux_sym_6549 h)⟩
theorem aux_sym_344 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (aux_sym_6549 fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.AuxStruct153 α τ) : Prop := ∀ (γ : Type) (ι : α → γ), aux_sym_360 a fun Ω _ c => p Ω (c ∘ ι)
theorem aux_sym_283 [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    auxDef_1846 (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := aux_sym_3724.ex (aux_sym_3724.and (aux_sym_9322 (h (α ⊕ τ) .inl) .inr) (aux_sym_9054 (h' (α ⊕ τ) .inl) .inr))
  aux_sym_3724.mono (by simp only [Fintype.card_empty]; omega) (aux_sym_3724.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem aux_sym_111 [Fintype τ] [Fintype γ] {r : C.AuxStruct153 γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    auxDef_1846 (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := aux_sym_3724.ex (aux_sym_3724.and (aux_sym_3724.zero (aux_sym_68.sub (aux_sym_68.mono (a.le_add_left a) (h _ .inl)) (aux_sym_68.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (aux_sym_3724.and (aux_sym_9322 (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (aux_sym_9322 (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  aux_sym_3724.mono (by simp only [Fintype.card_sum]; omega) (aux_sym_3724.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.AuxStruct153 α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem aux_sym_9569 (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => aux_sym_68.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem aux_sym_353 (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => aux_sym_68.var t
theorem aux_sym_187 (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => aux_sym_68.par (ι i)
theorem aux_sym_62 : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => aux_sym_68.mono zero_le_one aux_sym_68.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  aux_sym_68.mono (le_trans (by omega) (aux_sym_9569 b j k).1) (aux_sym_68.mul (h b γ ι) (h' b γ ι))
theorem aux_sym_60 (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  aux_sym_68.mono (le_trans (by omega) (aux_sym_9569 b j k).1) (aux_sym_68.sub (aux_sym_68.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (aux_sym_68.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem aux_sym_39 {r : Fin a → C.AuxStruct153 α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  aux_sym_68.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (aux_sym_9569 b k 1).1) (aux_sym_68.sum fun i => h i b γ ι)
theorem aux_decl_5 {r : τ → C.AuxStruct153 α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => aux_sym_68.mono (aux_sym_9569 b j k).2 (aux_sym_68.bind (h b γ ι) fun t => h' t b γ ι)
theorem aux_sym_4243 {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : aux_sym_2678 N e → α) : G B 1 fun _ _ c => aux_sym_7649 (c ∘ i) := fun _ _ ι =>
  aux_sym_68.mono (l.trans (pow_one B).ge) (aux_sym_68.aux_sym_7649 (ι ∘ i))
theorem aux_lem_23210 {p : C.AuxStruct153 α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => aux_sym_1602 (p Ω c) :=
  aux_decl_5 (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases aux_sym_62 fun t => aux_sym_353 t)
theorem aux_lem_21869 {M δ : ℕ} (σ : AuxStruct242 M κ δ) (l : M + 1 ≤ B) {p : C.AuxStruct153 (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  aux_decl_5 (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (aux_sym_353 _)) (Fin.cases (aux_sym_39 l fun i => mul (aux_sym_187 (σ.n i)) (aux_sym_353 i)) fun _ => up (aux_sym_353 _)))

theorem aux_sym_5826 (aux_sym_7180 : auxDef_12483) (fr : auxDef_12162) : auxDef_6957 := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold AuxStruct242.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    aux_decl_769 2 0 ((Le.aux_decl_256 (le_trans (by omega) (aux_le_lem_8309 0 _))).pow (Le.aux_decl_256 (le_trans (by omega) (aux_le_lem_8309 0 _))))
  have tr : ∀ {a} {P : AuxNs3009 (Fin σ.s)}, auxDef_1846 a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    aux_sym_7180 _ K F _ β b _ ⟨ty.1, fun R r => have e := aux_le_lem_10082 (j := 8) (l.trans (aux_decl_769 (n := 11) 3 2 ((Le.aux_sym_373 (a := 20)).mul ((Le.aux_decl_256 le_rfl).pow Le.aux_sym_373))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have aux_sym_9892 : g + 65536 ≤ T 2 g := aux_le_lem_8309 2 _
  generalize T 2 g = B at sz tr aux_sym_9892
  have aux_sym_6115 : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have aux_sym_619 : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := aux_sym_4243 sd σ.h
  have A := fun i => aux_sym_4243 sd (σ.a i)
  have Φ := fun i => aux_sym_4243 (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (aux_lem_23210 H) (by decide) aux_sym_6115
  have nd : ∀ {R : C.AuxStruct153 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (aux_sym_1602 (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (aux_sym_1602 (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (aux_sym_283 cf χ (h aux_sym_6115)) le_rfl; this
  have aux_sym_4779 : Irreducible (aux_sym_1602 (σ.H β)) := by
    have z := mt (tr (aux_sym_3724.zero (χ _ id)) aux_sym_619).1 hy.aux_sym_4779.ne_zero
    refine ⟨aux_sym_344.2 (((nd (up aux_sym_62)).2 ((aux_sym_344.1 hy.aux_sym_4779.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, aux_sym_2778, y2, h_step_28263⟩ := (tr (aux_sym_111 cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (aux_lem_23210 (aux_sym_4243 sd id)) (by decide) aux_sym_6115)) le_rfl).1 ⟨u, v, e, aux_sym_344.1 (not_or.1 n).1, aux_sym_344.1 (not_or.1 n).2⟩
    exact (hy.aux_sym_4779.isUnit_or_isUnit aux_sym_2778).elim (aux_sym_344.2 y2) (aux_sym_344.2 h_step_28263)
  have aux_sym_4684 : ∀ {R : C.AuxStruct153 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (aux_sym_1602 (σ.H β) ∣ R K β ↔ aux_sym_1602 (σ.H b) ∣ R F b) := fun h =>
    (aux_sym_3308 aux_sym_4779).trans ((not_congr (nd h)).trans (aux_sym_3308 hy.aux_sym_4779).symm)
  have aux_sym_5495 : ∀ {R : C.AuxStruct153 (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.auxDef_76 β (R K β) ↔ σ.auxDef_76 b (R F b)) := fun h =>
    aux_sym_4684 (up (aux_decl_5 h fun i => aux_lem_23210 (A i)))
  have π := fun i => aux_lem_21869 σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (aux_sym_9322 (τ := Empty) (aux_sym_68.sub (aux_sym_68.par (σ.h σ.μ)) (aux_sym_68.mono zero_le_one aux_sym_68.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans aux_sym_9892)) (Z.trans aux_sym_619))
  have aux_sym_6377 : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    aux_sym_68.mono (by rw [pow_one]; omega) (aux_sym_68.pow _ (aux_sym_68.var i))
  exact ⟨o, aux_sym_4779, mt (aux_sym_5495 (up (aux_sym_353 _))).1 hy.del, fun j => (aux_sym_4684 (up (aux_sym_60 (aux_lem_23210 (A _)) (mul (aux_lem_23210 (A _)) (aux_sym_353 _))))).2 (hy.aux_sym_1184 j),
    (aux_sym_5495 (up (aux_decl_5 (aux_lem_21869 σ (by omega) H) Φ))).2 hy.on, fun i => (aux_sym_5495 (up (aux_decl_5 (aux_sym_60 (mul (π i) (aux_sym_353 _)) (mul (π _) (aux_sym_353 i))) Φ))).2 (hy.eq i),
    mt (aux_sym_5495 (up (aux_decl_5 (mul (aux_sym_353 _) (π _)) Φ))).1 hy.off, fun i => (aux_sym_5495 (up (aux_sym_60 (aux_sym_6377 i) (aux_sym_39 (by omega) fun l =>
      mul (aux_sym_4243 (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.aux_sym_2907 i)⟩

end AuxNs3345.AuxNs4929
