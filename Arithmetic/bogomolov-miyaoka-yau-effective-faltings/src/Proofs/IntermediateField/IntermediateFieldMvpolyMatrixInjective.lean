import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs3
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.aux_sym_7037.IntermediateFieldMvpolyNs38

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96 MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aux_injective_lem_365 : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def aux_decl_80 (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem coeff_eq_lem_54 (a : Box n → k) (t : Box n) : (aux_decl_80 a).coeff (box t) = a t := by
  simp [aux_decl_80, coeff_monomial, aux_injective_lem_365.eq_iff]

theorem aeval_lem_67 (a : Box n → k) (z : Fin 2 → K) :
    aeval z (aux_decl_80 a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [aux_decl_80, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem aux_ne_zero_lem_347 {a : Box n → k} (h : a ≠ 0) : aux_decl_80 a ≠ 0 := fun e =>
  h (funext fun t => by rw [← coeff_eq_lem_54 a t, e]; rfl)

theorem aux_decl_200 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : AuxNs2369.AuxNs3650 n z G) :
    AuxNs400 (fun t : Box n => G.coeff (box t)) z := by
  have e : aux_decl_80 (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact coeff_eq_lem_54 _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (aux_eq_lem_11249 m (le 0) (le 1))
      rw [this, aux_decl_80, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← aeval_lem_67, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [aux_decl_80]

def auxDef_6023 (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → aux_sym_9762 k K) : Prop :=
  Set.range Q = aux_sym_7090 X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem AuxNs334 {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem aux_lem_169 {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : AuxStruct121}

theorem aux_sym_60 {W W' : Γ.P → Type} {y} (h : AuxNs3301 Γ W y) (e : ∀ π, W' π → W π) :
    AuxNs3301 Γ W' fun π x j => y π x (e π j) := AuxNs3301.intro fun _ ρ j => h.aux_lem_373 ρ fun π => e _ (j π)

theorem pull {C X s b} (h : aux_decl_755 Γ C X s b) (ρ : Hom Γ' Γ) : aux_decl_755 Γ' (ρ.aux_decl_235 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.aux_sym_939, h.aux_sym_8060.pull ρ⟩

theorem aux_lem_9109 {P : Type} [AuxNs32 P] {n : P → ℕ} (h : AuxNs5212 n) : AuxNs1384 fun π => Box (n π) :=
  (AuxNs1384.fin (h.add (.const 1))).aux_decl_100 (AuxNs1384.fin (h.add (.const 1)))

variable (aux_sym_9502 : aux_decl_471)
include aux_sym_9502

theorem aux_lem_21150 (wl : aux_decl_592) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : aux_decl_755 Γ C X s b) (hL : AuxNs5212 L) (hM : AuxNs5212 M)
    (hξ : AuxNs3301 Γ (fun π => Fin (M π)) ξ) (hQ : AuxNs6653 Γ C (fun π => Fin (M π)) Q) :
    AuxNs111 Γ fun π x => auxDef_6023 (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  aux_sym_9502.defs.and (wl.aux_sym_7090 h hL hM hQ) (aux_sym_9502.defs.fld_1068 (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => aux_sym_9502.aux_sym_8752.eq (hξ.aux_lem_373 ρ j) (aux_sym_9502.pl.val (h.cur.pull ρ) (hQ.aux_lem_373 ρ j) (h.x.pull ρ)))

theorem aux_eq_lem_11022 {C} {I J : Γ.P → Type} {A Q f} (h : AuxNs4528 Γ C) (hI : AuxNs1384 I) (aux_sym_5952 : AuxNs1384 J)
    (hA : AuxNs3301 Γ (fun π => I π × J π) A) (hQ : AuxNs6653 Γ C J Q) (hf : AuxNs5427 Γ C I f) :
    AuxNs111 Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  aux_sym_9502.defs.fld_1068 (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.aux_decl_100 aux_sym_5952)
    fun _ ρ j => aux_sym_9502.aux_sym_8752.eq (hA.aux_lem_373 ρ j)
      (aux_sym_9502.pl.val (h.pull ρ) (hQ.aux_lem_373 ρ fun π => (j π).2) (hf.aux_lem_373 ρ fun π => (j π).1))

theorem aux_decl_403 (wl : aux_decl_592) {P : Type} [AuxNs32 P] {V κ : P → Type} {n : P → ℕ} (hn : AuxNs5212 n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → AuxNs3853 → Prop)
    (hS : ∀ (Γ : AuxStruct121) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, AuxNs5212 ρ → AuxNs3301 Γ (fun π => V (ρ π)) y →
      AuxNs4528 Γ C → AuxNs111 Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, AuxNs397 (a π) fun y => S π y C) :
    complexDef_57 V (fun π y => ∃ C : AuxNs3853, C.AuxNs6552 (2 * n π) ∧ AuxNs400 (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, AuxNs397 (a π) fun y => ∃ C : AuxNs3853, C.AuxNs6552 (2 * n π) ∧ AuxNs400 (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : auxDef_1431 ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.aux_sym_939 ((aux_sym_9502.defs.var (Γ := .aux_sym_363 P) V).pull ρ) hC
  refine ⟨aux_sym_9502.cur.ex (Γ := (AuxStruct121.aux_sym_363 P).aux_sym_373 V)
    (R := fun π x C => AuxNs400 (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((AuxNs5212.const 2).mul hn)
    fun Γ ρ C hC => aux_sym_9502.defs.and (wl.model hC (hn.comp ρ.aux_sym_939)
      (aux_sym_60 ((aux_sym_9502.defs.var (Γ := .aux_sym_363 P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := aux_sym_9502.cur.list _ (aux_ne_zero_lem_347 h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aeval_lem_67 _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end aux_sym_5167.aux_sym_7037.IntermediateFieldMvpolyNs38
