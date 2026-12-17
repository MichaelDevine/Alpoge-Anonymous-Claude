import Proofs.MvPolynomial.MvpolyMatrixDet185
import Proofs.MvPolynomial.MvpolyPolyMatrix156

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One aux_sym_5167.V.aux_sym_7037.AuxNs3435
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

namespace AuxNs6038

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F}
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
  | none => exact mvpoly_lem_83 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [mvpoly_lem_226 _, mvpoly_lem_83 1]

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

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q)
    (hb : 2 * (b + 1) ≤ auxDef_4920 (card σ + r) g W D l')
    (h0 : aeval (aux_sym_77 𝓛 c₀ (aux_sym_5042 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (aux_sym_77 𝓛 c₀ (aux_sym_5042 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (aux_sym_77 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (aux_sym_77 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : aux_sym_388 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ aux_lem_33424 hP (aux_lem_16499 hQ)
  have hS := aeval_of_mvpoly_lem_47 hB (aux_sym_9237 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [mvpoly_lem_226 _, aux_lem_11049 k, mvpoly_lem_226 _]
  have := hI _ (aux_sym_6714 (by rw [mul_one]; omega) hS) (by
    rw [aeval_of_mvpoly_lem_103 h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_of_mvpoly_lem_103 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def aux_sym_9165 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → auxDef_87 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_eq_of_mvpoly_lem_41 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (aux_sym_77 𝓛 d w t) (rename (aux_sym_9165 j) P) = aux_sym_636 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem aux_decl_343 (h : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : aux_sym_388 2 (if a = b then 1 else 0 : MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using mvpoly_lem_66 (σ := auxDef_87 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 mvpoly_lem_83 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (aux_lem_8754 (mvpoly_lem_226 _) (mvpoly_lem_226 _)) hC (aux_le_lem_3338 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [aux_sym_77, aux_sym_2944, aux_sym_5042, h.point.dual, hab, this]
      · simp [aux_sym_77, aux_sym_2944, aux_sym_5042, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [aux_sym_77, aux_sym_2944] using h1

theorem aux_decl_207 (h : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : aux_sym_388 g R) (col : κ → auxDef_35 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, aux_sym_636 c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, aux_sym_2944 (aux_sym_5042 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, aux_sym_636 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * aux_sym_2944 (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (aux_sym_77 𝓛 d w t) (∑ l, rename (aux_sym_9165 (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, aux_sym_636 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * aux_sym_2944 w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_eq_of_mvpoly_lem_41]
    rfl
  have hB := sum_of_mvpoly_lem_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    aux_lem_8754 (aux_sym_10023 (mvpoly_lem_307 hR (.inr l))
        (aux_sym_9165 (s := s) (r' := r') (Ξ := Ξ) j))
      (aux_lem_8754 (mvpoly_lem_226 (.inr (.inl (.inl (j l))) : auxDef_87 𝓛 s r' Ξ))
          (mvpoly_lem_226 (.inr (.inl (col l)) : auxDef_87 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (mvpoly_lem_83 _) (aux_le_lem_3338 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem aux_decl_369 (h : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (aux_sym_6589 : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (auxDef_87 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : AuxNs4590 (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (aux_sym_77 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (aux_sym_6714 (by omega) (mvpoly_lem_226 _))
        (aux_sym_6714 (by omega) (det_of_mvpoly_matrix_lem_9 M fun _ _ => mvpoly_lem_226 _))
    (aux_le_lem_3338 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact aux_sym_6589 (nm p)

end AuxNs6038

theorem aux_lem_16398 : AuxNs6038 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI aux_sym_6589
  refine ⟨fun a b => AuxNs6038.aux_decl_343 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    AuxNs6038.aux_decl_369 h hI aux_sym_6589⟩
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

end aux_sym_5167.AuxNs108.AuxNs400

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

private theorem of_mvpoly_lem_408 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem of_mvpoly_lem_335 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem of_mvpoly_lem_379 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem aux_sym_2151 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = aux_sym_636 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = aux_sym_636 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [aux_sym_636]
    · rintro (k | l) <;> simp [aux_sym_636]
  exact RingHom.congr_fun h P

private theorem mvpoly_eq_zero_lem_7 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem aux_lem_13021 : finsetDef_250 := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (mvpolyDef_219 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => of_mvpoly_lem_335 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (mvpolyDef_219 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => of_mvpoly_lem_379 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact of_mvpoly_lem_408 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact of_mvpoly_lem_408 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aux_sym_2151]
      exact hA.zero i
  · intro v aux_sym_6589 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact aux_sym_6589 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, mvpoly_eq_zero_lem_7] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have aux_sym_6395 := hA.aeval_fld_4
      rw [aux_sym_343, AlgHom.map_det] at aux_sym_6395
      by_contra aux_sym_8036
      refine aux_sym_6395 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, aux_sym_8036, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end aux_sym_5167.AuxNs108.AuxNs400

end

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs400
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.One
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
variable {F : Type} [Field F]

namespace AuxNs6539

private theorem aeval_eq_of_mvpoly_lem_60 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_636 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def aux_sym_2044 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem of_mvpoly_card_lem_3 (hB : AuxNs3435) (hIQ : AuxNs5663) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (aux_sym_9065 : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_step_11937 : q ∘ co = x)
    (hsym : ∀ f, aux_sym_388 e (num f) ∧ aux_sym_388 e (den f) ∧ aux_sym_636 (Sum.elim aux_sym_9065 c') x (den f) ≠ 0 ∧
      aux_sym_636 (Sum.elim aux_sym_9065 c') x (den f) * q (sym f) = aux_sym_636 (Sum.elim aux_sym_9065 c') x (num f))
    (hunit : ∀ f, IsUnit (aux_sym_636 cS (v ∘ co) (den f)) ∧
      v (sym f) * aux_sym_636 cS (v ∘ co) (den f) = aux_sym_636 cS (v ∘ co) (num f))
    (h_step_33593 : ∀ h, aux_sym_388 (2 * (m + 1) * (card Ψ * e + 1)) h → aux_sym_636 (Sum.elim aux_sym_9065 c') x h = 0 →
      aux_sym_636 cS (v ∘ co) h = 0) :
    mvpolyAevalDef_59 m (Sum.elim aux_sym_9065 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim aux_sym_9065 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← aeval_eq_of_mvpoly_lem_60, ← aeval_eq_of_mvpoly_lem_60]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← aeval_eq_of_mvpoly_lem_60, ← aeval_eq_of_mvpoly_lem_60, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← aeval_eq_of_mvpoly_lem_60] at h0 ⊢
      exact h_step_33593 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim aux_sym_9065 c') x) (q ∘ sym) ∘ aux_sym_2044 =
      Sum.elim aux_sym_9065 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_step_11937 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ aux_sym_2044 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : aux_sym_388 m (rename (aux_sym_2044 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem eq_of_matrix_card_lem (hB : AuxNs3435) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F} {𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_step_34073 : MvpolyMatrixDetStruct 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_step_11937 : q ∘ co = x)
    (h_step_33593 : mvpolyAevalDef_59 (auxDef_4920 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := auxDef_4920 (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, auxDef_4920]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → aux_sym_388 a P →
      aux_sym_388 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), aux_sym_388 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg AuxNs4590.x h_step_34073.names) l
  have h_step_18431 : q (co l) = x l := congrFun h_step_11937 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_step_18431.trans hx.symm
    have := h_step_33593 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_step_34073.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : aux_sym_388 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : aux_sym_388 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have aux_sym_1264 : aux_sym_388 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF aux_sym_1264
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_step_18431.symm)
    have := h_step_33593 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end AuxNs6539

open AuxNs6539 in
theorem aux_lem_5559 : AuxNs6539 := by
  intro hB hIQ hE hC h_step_24630 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' aux_sym_9735 x V A ν q num den co sym hM
    h_step_11937 h_step_34073 hsym S _ c T Θ v hI hP hT hunit h_step_33593
  have h_step_9351 := of_mvpoly_card_lem_3 hB hIQ (auxDef_4920 (card σ + r) g W D l') e c₀ c' x
      (c ∘ aux_sym_9735) q v co sym num den
    h_step_11937 hsym hunit h_step_33593
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (eq_of_matrix_card_lem hB h_step_34073 h_step_11937 h_step_9351 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) T v h_step_34073 h_step_9351 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) v h_step_34073 h_step_9351 hu,
    h_step_24630 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ aux_sym_9735 ∘ Sum.inl) v h_step_34073 h_step_9351 hu⟩

end aux_sym_5167.AuxNs108.AuxNs400

end
