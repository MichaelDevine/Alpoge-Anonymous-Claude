import Proofs.Computability.PrimeComputableListExists
import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Computability.PrimeComputableList

namespace AuxNs1944

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def aux_sym_387 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem aux_eq_lem_1380 {Ω : Type} (v : ℕ → Ω) : aux_sym_387 [] v = v := by
  funext i; simp [aux_sym_387]

theorem eq_of_list_lem_134 {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    aux_sym_387 (x :: w) v = fun i => Nat.casesOn i x (aux_sym_387 w v) := by
  funext i; cases i <;> simp [aux_sym_387]

theorem eq_of_list_lem_100 {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    aux_sym_387 w v i = w[i] := by
  simp [aux_sym_387, h]

theorem aux_eq_lem_5425 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    aux_sym_387 w v (n + i) = v i := by
  subst h; simp [aux_sym_387]

theorem AuxNs344.aux_lem_20008 (h : AuxNs344 P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    AuxNs344 Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem AuxNs344.aux_decl_246 (h : AuxNs344 P) : AuxNs344 fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), aux_sym_7783.computable_lem_5 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.aux_decl_400 (h : AuxNs344 P) (h' : AuxNs344 Q) :
    AuxNs344 fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5 hφ hψ),
    fun a p _ v => by simp only [h, h', aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.comp {B : Type} [Primcodable B] (h : AuxNs344 P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    AuxNs344 fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .aux_sym_9758 (l b) (φ (g b)),
    aux_sym_7783.computable_lem_5 (Computable.const 6) (aux_sym_7783.computable_lem_5 (aux_sym_7783.aux_decl_126 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

theorem AuxNs344.index {B : Type} [Primcodable B] (h : AuxNs344 P) {g : B → A}
    (hg : Computable g) : AuxNs344 fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem AuxNs344.const {q : A → Prop} (hq : ComputablePred q) :
    AuxNs344 fun a _ _ _ => q a := by
  classical
  exact ((AuxNs2075.aux_lem_591 hq AuxNs2075.aux_sym_256 AuxNs2075.aux_sym_62).eq AuxNs2075.aux_sym_256).aux_lem_20008 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem list_iff_of_prime_lem (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : aux_sym_7387) (v : ℕ → PadicAlgCl p) :
    (aux_sym_7387.ex^[n] φ).aux_sym_305 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.aux_sym_305 p (aux_sym_387 w v) := by
  induction n generalizing φ with
  | zero => simp [aux_eq_lem_1380]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [eq_of_list_lem_134]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [eq_of_list_lem_134] at hx⟩

theorem AuxNs344.list_eq_of_computable_lem_2 (h : AuxNs344 P) {n : A → ℕ} (hn : Computable n) :
    AuxNs344 fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (aux_sym_387 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => aux_sym_7387.ex^[n a] (φ a), (aux_sym_7783.iterate (h := fun _ c => Nat.pair 5 c)
    (aux_sym_7783.computable_lem_5 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, list_iff_of_prime_lem]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, aux_sym_7387.aux_sym_293]

theorem AuxNs344.mem_of_computable_list_lem_5 {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : AuxNs344 R)
    {l : A → List B} (hl : Computable l) :
    AuxNs344 fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_7387.eq (.nat 0) (.nat 0)).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5
        (hφ.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_7387.aux_sym_305]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem AuxNs344.prime_list_exists_lem [Primcodable aux_sym_4014] {e : AuxNs2209} (he : AuxNs856 e) (h : AuxNs344 P) :
    ComputablePred fun x : A × ℕ × List aux_sym_4014 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (aux_sym_7783.aux_lem_18339 he.sat (g := fun x : A × ℕ × List aux_sym_4014 => ((x.2.1, (φ x.1).aux_sym_293), x.2.2))
    (((aux_sym_7783.aux_decl_90 Computable.snd).pair (hφ.comp Computable.fst)).pair (aux_sym_7783.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (aux_sym_7387.aux_lem_21362 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end AuxNs1944
