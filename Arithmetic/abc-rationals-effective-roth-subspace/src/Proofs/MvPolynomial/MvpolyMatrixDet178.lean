import Proofs.MvPolynomial.MvpolyMatrixDetDefs10
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs6038

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : AuxNs455 σ r}
  {𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev auxDef_87 (𝓛 : AuxNs455 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (auxDef_35 (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def aux_sym_77 (𝓛 : AuxNs455 σ r) {S : Type} (d : 𝓛.γ → S) (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    auxDef_87 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (aux_sym_2944 w) t)

open Classical in
def mvpolyDef_146 (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (aux_sym_2944 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def aux_sym_9237 (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : auxDef_87 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvpolyDef_146 𝒩 nm) (X ∘ .inr))

theorem aux_eq_lem_4276 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : AuxNs4590 ι s s' r' S)
    (k : auxDef_35 ι s s' r') :
    aux_sym_2944 (z.map f) k = f (aux_sym_2944 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem aux_lem_11049 (k : auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') :
    aux_sym_388 1 (mvpolyDef_146 𝒩 nm k) := by
  unfold mvpolyDef_146
  cases aux_sym_2944 𝒩.name k with
  | none => exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _, AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 1]

theorem aeval_lem_29 (hn : ∀ k φ, aux_sym_2944 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvpolyDef_146 𝒩 nm k) =
        aux_sym_2944 (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [aux_eq_lem_4276]
  unfold mvpolyDef_146
  cases hk : aux_sym_2944 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aeval_of_mvpoly_lem_103 (hn : ∀ k φ, aux_sym_2944 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (aux_sym_9237 𝒩 nm) H) =
      aeval (aux_sym_77 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [aux_sym_9237, aux_sym_77]
  · simp [aux_sym_9237, aux_sym_77, aeval_lem_29 hn]
  · simp [aux_sym_9237, aux_sym_77]

theorem aux_le_lem_3338 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ auxDef_4920 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ auxDef_4920 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ auxDef_4920 N g W D l' := by
  unfold auxDef_4920 auxDef_621
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q)
    (hb : 2 * (b + 1) ≤ auxDef_4920 (card σ + r) g W D l')
    (h0 : aeval (aux_sym_77 𝓛 𝓛.c (aux_sym_5042 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (aux_sym_77 𝓛 𝓛.c (aux_sym_5042 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (aux_sym_77 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (aux_sym_77 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : aux_sym_388 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 hP (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499 hQ)
  have hS := AuxNs3157.AuxNs210.AuxNs3435.aeval_of_mvpoly_lem_47 hB (aux_sym_9237 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _, aux_lem_11049 k,
        AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _]
  have := hI _ (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by rw [mul_one]; omega) hS) (by
    rw [aeval_of_mvpoly_lem_103 h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_of_mvpoly_lem_103 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def aux_sym_9165 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → auxDef_87 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_eq_of_mvpoly_lem_41 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (aux_sym_77 𝓛 d w t) (rename (aux_sym_9165 j) P) = aux_sym_416 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem aux_decl_343 (h : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : aux_sym_388 2 (if a = b then 1 else 0 : MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (σ := auxDef_87 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)
        (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _)) hC (aux_le_lem_3338 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [aux_sym_77, aux_sym_2944, aux_sym_5042, h.point.dual, hab, this]
      · simp [aux_sym_77, aux_sym_2944, aux_sym_5042, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [aux_sym_77, aux_sym_2944] using h1

theorem aux_decl_207 (h : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : aux_sym_388 g R) (col : κ → auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, aux_sym_416 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, aux_sym_2944 (aux_sym_5042 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, aux_sym_416 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * aux_sym_2944 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (aux_sym_77 𝓛 d w t)
        (∑ l, rename (aux_sym_9165 (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, aux_sym_416 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * aux_sym_2944 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_eq_of_mvpoly_lem_41]
    rfl
  have hB := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023
        (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_307 hR (.inr l))
        (aux_sym_9165 (s := s) (r' := r') (Ξ := Ξ) j))
      (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 (.inr
          (.inl (.inl (j l))) : auxDef_87 𝓛 s r' Ξ))
          (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 (.inr (.inl (col l)) : auxDef_87 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _) (aux_le_lem_3338 g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem aux_decl_369 (h : MvpolyMatrixDetStruct 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (aux_sym_6589 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (aux_sym_77 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
            (by omega) (AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 M fun _ _ =>
                AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
    (aux_le_lem_3338 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact aux_sym_6589 (nm p)

end AuxNs6038

theorem aux_lem_16398 : AuxNs6038 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI aux_sym_6589
  refine ⟨fun a b => AuxNs6038.aux_decl_343 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, AuxNs6038.aux_decl_369 h hI aux_sym_6589⟩
  · exact AuxNs6038.aux_decl_207 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact AuxNs6038.aux_decl_207 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.aux_sym_8078 a).1 i) fun _ => rfl
  · exact AuxNs6038.aux_decl_207 h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact AuxNs6038.aux_decl_207 h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.aux_sym_8078 a).2 i hi) fun _ => rfl

end aux_sym_4781.aux_sym_9190.AuxNs207
