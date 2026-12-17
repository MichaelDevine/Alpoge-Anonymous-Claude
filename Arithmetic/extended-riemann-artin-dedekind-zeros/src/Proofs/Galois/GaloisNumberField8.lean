module

public import Proofs.Galois.GaloisNumberFieldAlgHom29
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
open scoped NumberField

namespace aux_sym_10207.AuxNs316.GaloisNumberFieldNs15
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def auxDef_5668 (G : AuxNs6046 b c) (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 (G.n - (j + 1)))
      (aux_sym_1850 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * auxDef_5668 G t y j))

theorem aux_eq_lem_11148 (G : AuxNs6046 b c) (top : aux_sym_1797 → 𝓞 L) (ω : aux_sym_1797) (j : ℕ) :
    G.auxDef_10113 top j ω = auxDef_5668 G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [AuxNs6046.auxDef_10113, auxDef_5668, ih]

theorem aux_eq_lem_4157 (G : AuxNs6046 b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : auxDef_5668 G t y j = auxDef_5668 G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [auxDef_5668, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem aux_eq_lem_373 (G : AuxNs6046 b c) (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) {k : ℕ} (hk : k < G.n) :
    auxDef_5668 G t y (G.n - k) = aux_sym_1850 b (zmodDef_268 b (G.aux_sym_10933 k) (aux_sym_1850 b (y k) + G.π k * auxDef_5668 G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem aux_eq_lem_3092 (G : AuxNs6046 b c) (t : 𝓞 L) (y : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k)) {k : ℕ} (hk : k < G.n) :
    zmodDef_268 b (G.aux_sym_10933 k) (auxDef_5668 G t y (G.n - k)) = y k + zmodDef_268 b (G.aux_sym_10933 k) (G.π k * auxDef_5668 G t y (G.n - (k + 1))) := by
  rw [aux_eq_lem_373 G t y hk, aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846]

def auxDef_9795 (G : AuxNs6046 b c) (x : (k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) : ∀ k : ℕ, aux_sym_8728 D (G.aux_sym_10933 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def aux_decl_26 (G : AuxNs6046 b c) (t : 𝓞 L) (x : (k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k)) : (k : Fin G.n) → aux_sym_8728 D (G.aux_sym_10933 k) :=
  fun k => zmodDef_268 b (G.aux_sym_10933 k) (auxDef_5668 G t (auxDef_9795 G x) (G.n - k))

theorem aux_injective_lem_180 (G : AuxNs6046 b c) (t : 𝓞 L) : Function.Injective (aux_decl_26 G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, auxDef_5668 G t (auxDef_9795 G x) (G.n - k) = auxDef_5668 G t (auxDef_9795 G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [aux_decl_26, aux_eq_lem_373 G t _ k.2, aux_eq_lem_2846] at e ⊢
    rw [e]
  have aux_sym_4918 : ∀ k : Fin G.n,
      auxDef_5668 G t (auxDef_9795 G x) (G.n - (k + 1)) = auxDef_5668 G t (auxDef_9795 G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [aux_decl_26] at e
  rw [aux_eq_lem_3092 G t (auxDef_9795 G x) k.2, aux_eq_lem_3092 G t (auxDef_9795 G x') k.2, aux_sym_4918 k] at e
  have e' := add_right_cancel e
  simpa [auxDef_9795, k.2] using e'

end aux_sym_10207.AuxNs316.GaloisNumberFieldNs15

namespace aux_sym_10207.AuxNs316.AuxNs6126
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316 aux_sym_10207.AuxNs316.AuxNs4043

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_10571 (w : AuxNs1686 L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (h_step_37551 : aux_sym_9292 = G.R ∨ ∃ j < G.N, aux_sym_9292 = G.aux_sym_491 j)
    (c' : ℤ) : AuxNs2909 fun o (k : Fin G.n) => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w c' aux_sym_9292) k o) := by
  classical
  let E : aux_sym_1797 → ((k : Fin G.n) → aux_sym_8728 w.D (G.aux_sym_10933 k)) := fun ω k => G.X k ω
  have hU : aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_sym_4249.aux_sym_1256.aux_sym_352 E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)))) := G.aux_sym_4795
  obtain ⟨hE, -, hI⟩ := aux_sym_4249.aux_sym_1256.aux_sym_3104.1 hU
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep E aux_sym_9292 := by
    refine aux_sym_4249.aux_sym_1256.Indep.mono hI (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 E) ?_
    intro ω ω' h
    rcases h_step_37551 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : aux_sym_8728 w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → aux_sym_8728 w.D (G.aux_sym_10933 k)) ≃ ((k : Fin G.n) → aux_sym_8728 w.D (G.aux_sym_10933 k)) := fun z =>
    Equiv.ofBijective (GaloisNumberFieldNs15.aux_decl_26 G ((c' : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) z))
      (GaloisNumberFieldNs15.aux_injective_lem_180 G _).bijective_of_finite
  have h_step_45126 := (aux_sym_4249.aux_sym_1256.Indep.aux_sym_4519 hE h_step_23585 e).1
  convert h_step_45126 using 1
  funext o k
  show zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (auxDef_9061 w c' aux_sym_9292) k o) =
    GaloisNumberFieldNs15.aux_decl_26 G ((c' : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (aux_sym_9292 o)) (E o) k
  simp only [GaloisNumberFieldNs15.aux_decl_26, AuxNs6046.small, GaloisNumberFieldNs15.aux_eq_lem_11148]
  congr 1
  exact GaloisNumberFieldNs15.aux_eq_lem_4157 G _ (by omega) (fun m _ hm => by simp [GaloisNumberFieldNs15.auxDef_9795, hm, E])

end aux_sym_10207.AuxNs316.AuxNs6126
