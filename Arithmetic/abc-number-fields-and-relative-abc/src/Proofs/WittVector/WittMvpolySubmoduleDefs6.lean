import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.WittVector.WittNumberFieldPlaceMem
import Proofs.WittVector.WittMvpolySubmodule115

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

structure AuxStruct29 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (AuxNs265 p)
  num : β → MvPolynomial α (AuxNs265 p)
  ρ : κ → MvPolynomial α (AuxNs265 p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  aux_sym_974 : 0 < n
  aux_sym_7896 : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  fld_2196 : c ^ 3 ≤ k'
  mvpoly_fld_7 : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  fld_1432 : ∀ i, (ρ i).totalDegree ≤ N
  fld_854 : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  fld_988 : aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ≠ 0
  T : AuxNs536 (aux_sym_7932 p) n (α ⊕ β) →ₗ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) n (α ⊕ β)
  aux_sym_2474 : ∀ F A, T (pull p (aux_sym_7932 p) n .inl F * A) = pull p (aux_sym_7932 p) n .inl F * T A
  T_one : T 1 = aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ^ n
  aux_sym_1176 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) →
      A ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω δ →
    T A ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  fld_2498 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b → auxDef_2247 p (aux_sym_7932 p) n den num A →
    aux_sym_5221 p (aux_sym_7932 p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      aux_sym_8787 p (aux_sym_7932 p) n b (rel p (aux_sym_7932 p) n den num) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (b + n * N * b : ℕ)
  aux_sym_6574 : wittDef_12 p (aux_sym_7932 p) n
  aux_sym_10562 : aux_sym_5167.V.aux_sym_280.wittPrimeDef_11
  aux_sym_7162 : AuxNs4162

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

def coeffDef_34 : AuxNs536 (aux_sym_7932 p) D.n α := (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p _ (aux_sym_7932 p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (AuxNs536 (aux_sym_7932 p) D.n α)

def aux_sym_10398 : aux_sym_3628 p α D.Field := fun a =>
  WittVector.map (algebraMap (AuxNs536 (aux_sym_7932 p) D.n α) D.Field) (aux_sym_3790 p (fun _ : α => D.n) (aux_sym_7932 p) a)

def wittDef_26 : WittVector p D.Field := Ring.inverse (wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 D.den)

def aux_sym_296 : aux_sym_3628 p (α ⊕ β) D.Field := Sum.elim D.aux_sym_10398 fun l =>
    D.wittDef_26 * wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.num l)

def algHomDef_22 : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β) →ₐ[aux_sym_7932 p] D.Field := ev (aux_sym_7932 p) _ D.aux_sym_296

def aux_decl_369 (b : ℝ) : Submodule (aux_sym_7932 p) D.Field :=
  submoduleDef_114 p (aux_sym_7932 p) D.n (fun o : Option α => o.elim D.wittDef_26 D.aux_sym_10398) b

def aux_decl_31 : Submodule (aux_sym_7932 p) D.Field :=
  submoduleDef_112 p (aux_sym_7932 p) D.n D.k fun i => wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.ρ i)

def submodule_aux_3 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.aux_decl_369 D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β), P ∈ submoduleDef_45 p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ submoduleDef_45 p _ _ 1 D.k ∧
        R ∈ submoduleDef_45 p _ _ 1 D.k ∧
      q ∈ Submodule.span (aux_sym_7932 p) {D.algHomDef_22 P} * D.aux_decl_369 D.k ⊔ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k ∧
      D.algHomDef_22 (P - coeffDef_24 p (aux_sym_7932 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.aux_decl_31) * D.aux_decl_369 D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.aux_decl_31) * D.aux_decl_369 D.k

def aux_sym_359 : aux_sym_3628 p (Option (β ⊕ κ)) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (aux_sym_3790 p _ (aux_sym_7932 p)) (mvpolyOptionDef_24 D.den D.num D.ρ i)

def aux_sym_195 (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def aux_sym_10904 (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) +
      (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def aux_sym_8607 (j : ℕ) : Submodule (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) :=
  wittMvpolySubmoduleDef_24 p D.n D.k' (mvpolyOptionDef_24 D.den D.num D.ρ) D.aux_sym_195 D.aux_sym_10904 D.τ D.bound j

def submoduleDef_32 : Submodule (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool)) := aux_sym_8787 p (aux_sym_7932 p) D.n D.k' D.aux_sym_359

def aux_sym_8958 : AuxNs536 (aux_sym_7932 p) D.n α →ₐ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (aux_sym_7932 p) D.n fun a => .inl (.inl a)

def algHomDef_34 : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β) →ₐ[aux_sym_7932 p] AuxNs536 (aux_sym_7932 p) D.n ((α ⊕ β) ⊕ Bool) :=
  pull p (aux_sym_7932 p) D.n .inl

def aux_decl_97 : ℕ := (D.N + 2) * (D.k + 1)

def aux_sym_9082 (a : ℕ) : ℕ := D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 *
    (D.H + 2) ^ D.len

def auxDef_2926 : ℕ := 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len)

def auxDef_9520 : ℕ := D.n * D.auxDef_2926

def AuxNs4199 (𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.aux_decl_31) ^ ((D.H + 2) ^ a) * D.aux_decl_369 (D.aux_sym_9082 a), ∀ Q : AuxNs536 (aux_sym_7932 p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.coeffDef_34 ^ D.auxDef_9520 * y →
    D.aux_sym_8958 Q ∈ (D.aux_sym_8607 (3 * a) ⊔ D.submoduleDef_32) * submoduleDef_45 p _ (aux_sym_7932 p) 1 (D.c ^ 2 : ℕ)

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs377

theorem aux_le_lem_7956 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) *
        (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_step_269 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_step_23650 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_step_6837 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_step_39230 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 +
          (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_step_39230 (Nat.le_mul_of_pos_right _ h_step_23650)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_step_6837) h_step_269
    _ = (s * h) ^ 10 := by ring

end AuxNs377

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

theorem aux_le_lem_4077 : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.aux_sym_7896]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem aux_le_lem_3655 : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.aux_le_lem_4077
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.fld_2196

theorem aux_le_lem_9225 :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.auxDef_2926 + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.aux_sym_7896]
  exact AuxNs377.aux_le_lem_7956 D.N D.n D.k D.t D.H D.len

theorem aux_le_lem_3246 {a : ℕ} (ha : a < D.len) :
    D.aux_sym_9082 (a + 1) + D.aux_decl_97 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.aux_sym_9082 a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) =
      (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold aux_sym_9082
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.aux_decl_97 * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem aux_le_lem_8944 {a : ℕ} (ha : a ≤ D.len) :
    D.aux_sym_9082 a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.auxDef_2926 := by
  have hk : (D.N + 1) * D.k ≤ D.aux_decl_97 := by unfold aux_decl_97; nlinarith
  unfold aux_sym_9082 auxDef_2926
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
        Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.aux_decl_97 * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.aux_decl_97 * (D.H + 2) ^ D.len +
          D.aux_decl_97 * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.aux_decl_97 ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.aux_decl_97 * (D.H + 2) ^ (D.len + 1) + D.aux_decl_97 * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) + D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := by ring

theorem aux_le_lem_7114 : (D.H + 2) ^ D.len * D.k ≤ D.aux_sym_9082 D.len := by
  have hk : D.k ≤ D.aux_decl_97 := by unfold aux_decl_97; nlinarith
  unfold aux_sym_9082
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.aux_decl_97]
  exact Nat.mul_le_mul_left _ hk

theorem aux_le_lem_8800 {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.aux_decl_97 ≤
    D.auxDef_2926 := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  unfold auxDef_2926
  calc (D.H + 2) ^ (a + 1) * D.aux_decl_97 ≤ (D.H + 2) ^ (2 * D.len) * D.aux_decl_97 :=
        Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.aux_decl_97) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.aux_decl_97 * (D.H + 2) ^ (2 * D.len) := by ring

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

private theorem aux_eq_lem_15879 : D.aux_sym_296 ∘ Sum.inl = D.aux_sym_10398 := rfl

private theorem alg_hom_eq_lem_37 (F : AuxNs536 (aux_sym_7932 p) D.n α) :
    ev (aux_sym_7932 p) (fun _ : α => D.n) D.aux_sym_10398 F = algebraMap _ D.Field F := by
  have h : ev (aux_sym_7932 p) (fun _ : α => D.n) D.aux_sym_10398 =
      IsScalarTower.toAlgHom (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aux_lem_23598, IsScalarTower.coe_toAlgHom', aux_sym_10398, WittVector.map_coeff]
    simp [aux_sym_3790, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem witt_alg_hom_of_mvpoly_lem_2 (P : MvPolynomial α (AuxNs265 p)) :
    wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 P =
      WittVector.map (algebraMap (AuxNs536 (aux_sym_7932 p) D.n α) D.Field)
          (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p _ (aux_sym_7932 p)) P) := by
  rw [wittMvpolyRingHomDef, wittMvpolyRingHomDef, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem aux_eq_lem_16152 : pull p (aux_sym_7932 p) D.n .inl D.coeffDef_34 = aux_sym_5221 p (aux_sym_7932 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0)
      (aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_eval_of_mvpoly_lem (p := p) (K := aux_sym_7932 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeffDef_34, map_pow, aux_sym_5221, wittMvpolyRingHomDef, wittMvpolyRingHomDef, coe_eval₂Hom, coe_eval₂Hom,
      MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem coeff_ne_zero_lem_5 : (wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [aux_eq_lem_15879, witt_alg_hom_of_mvpoly_lem_2, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.fld_988 ?_
  rw [← aux_eq_lem_16152, coeffDef_34, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem aux_eq_lem_6626 : wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 D.den * D.wittDef_26 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.coeff_ne_zero_lem_5)

theorem aux_lem_21515 (l : β) :
    wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) D.den * D.aux_sym_296 (.inr l) =
        wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) (D.num l) := by
  rw [aux_eq_lem_15879, show D.aux_sym_296 (.inr l) =
      D.wittDef_26 * wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.num l) from rfl,
    ← mul_assoc, aux_eq_lem_6626, one_mul]

theorem aux_lem_31100 (F : AuxNs536 (aux_sym_7932 p) D.n α) : D.algHomDef_22 (pull p (aux_sym_7932 p) D.n .inl F) =
    algebraMap _ D.Field F := by
  rw [algHomDef_22, (D.aux_sym_6574 Sum.inl Sum.inl_injective).2.2.1, aux_eq_lem_15879, alg_hom_eq_lem_37]

theorem aux_injective_lem_105 : Function.Injective (ev (aux_sym_7932 p) (fun _ : α => D.n) (D.aux_sym_296 ∘ .inl)) := by
  intro F G h
  rw [aux_eq_lem_15879, alg_hom_eq_lem_37, alg_hom_eq_lem_37] at h
  exact IsFractionRing.injective _ _ h

theorem submodule_exists_lem (h : auxDef_5240 p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field, D.submodule_aux_3 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.aux_sym_296 D.wittDef_26 D.aux_eq_lem_6626 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : AuxStruct29 p α β κ)

private theorem aux_lem_19202 (F : AuxNs536 (aux_sym_7932 p) D.n α) : D.algHomDef_34 (pull p (aux_sym_7932 p) D.n .inl F) =
    D.aux_sym_8958 F := by
  have h1 : pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (aux_sym_7932 p) _ (fun s => aux_sym_3790 p (fun _ : α ⊕ β => D.n) (aux_sym_7932 p) (Sum.inl s)) F := rfl
  rw [algHomDef_34, aux_sym_8958, h1, aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_3436]
  simp only [aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_lem_44]
  rfl

private theorem witt_lem_24 (l : β) :
    WittVector.map (pull p (aux_sym_7932 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (aux_sym_7932 p) D.n D.den D.num l) = D.aux_sym_359 (some (.inl l)) := by
  simp only [rel, aux_sym_359, mvpolyOptionDef_24, wittMvpolyRingHomDef, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub,
      map_mul,
    aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_eval_of_mvpoly_lem,
        aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_lem_44, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_step_2843 : 2 * b ≤ D.k') (he : e * D.N ≤ b)
    {A : AuxNs536 (aux_sym_7932 p) D.n (α ⊕ β)}
    {Q : AuxNs536 (aux_sym_7932 p) D.n α} (hA : A ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b) (hQ : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b)
    (h : algebraMap _ D.Field D.coeffDef_34 ^ e * D.algHomDef_22 A = algebraMap _ D.Field Q) :
    D.aux_sym_8958 D.coeffDef_34 ^ (e + D.n * (2 * b - 1)) * D.algHomDef_34 (D.T A) -
      D.aux_sym_8958 D.coeffDef_34 ^ (D.n * (2 * b)) * D.aux_sym_8958 Q ∈
        D.submoduleDef_32 * submoduleDef_45 p _ (aux_sym_7932 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_step_10505, hpd⟩ : ∃ h_step_10505, pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) D.coeffDef_34 = h_step_10505 := ⟨_, rfl⟩
  have h_step_33835 : aux_sym_5221 p (aux_sym_7932 p) D.n (β := β) D.den = h_step_10505 := D.aux_eq_lem_16152.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_step_10505 ^ e * A - pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_step_13826 : ev (aux_sym_7932 p) _ D.aux_sym_296 A' = 0 := by
    change D.algHomDef_22 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.aux_lem_31100, D.aux_lem_31100, h, sub_self]
  have h_step_17180 : auxDef_2247 p (aux_sym_7932 p) D.n D.den D.num A' :=
    D.aux_sym_7162 p (aux_sym_7932 p) α β D.Field D.n D.den D.num D.aux_sym_296 A' D.aux_sym_974 D.aux_injective_lem_105
        D.coeff_ne_zero_lem_5
      D.aux_lem_21515 h_step_13826
  have h_step_46701 := D.aux_sym_6574 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_step_21828 : pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 b :=
    h_step_46701.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have aux_sym_5406 : h_step_10505 ^ e ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (e * D.N : ℕ) := by
    have := aux_mem_lem_1507 (aux_sym_5167.V.aux_sym_309.AuxNs2723.mem_of_witt_mvpoly_lem_11 (β := β) D.aux_sym_974 D.mvpoly_fld_7) e
    rw [h_step_33835] at this
    simpa [Nat.cast_mul] using this
  have h_step_3585 : A' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 (aux_sym_3570 aux_sym_5406 hA) ?_)
      (aux_sym_5167.V.aux_sym_309.AuxNs2723.aux_sym_3449 h_step_21828 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.fld_2498 (2 * b) A' (by omega) h_step_3585 h_step_17180
  rw [h_step_33835] at hT
  have h_step_35624 : D.T A' = h_step_10505 ^ e * D.T A - pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q * h_step_10505 ^ D.n := by
    have h_step_8187 : D.T (pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q) =
        pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q * h_step_10505 ^ D.n := by
      rw [← mul_one (pull p (aux_sym_7932 p) D.n (Sum.inl : α → α ⊕ β) Q), D.aux_sym_2474, D.T_one, mul_one, h_step_33835]
    rw [hA', map_sub, h_step_8187, ← hpd, ← map_pow, D.aux_sym_2474]
  have h_step_2030 : h_step_10505 ^ (e + D.n * (2 * b - 1)) * D.T A - h_step_10505 ^ (D.n * (2 * b)) * pull p (aux_sym_7932 p) D.n
      (Sum.inl : α → α ⊕ β) Q =
      h_step_10505 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_step_35624, h2]
    ring
  have h_step_30039 : (aux_sym_8787 p (aux_sym_7932 p) D.n (2 * b) (rel p (aux_sym_7932 p) D.n D.den D.num)).map
      D.algHomDef_34.toLinearMap ≤ D.submoduleDef_32 :=
    ((D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2
        (some ∘ Sum.inl) _ D.aux_sym_359 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.witt_lem_24 l]).trans (aux_sym_5167.aux_sym_10678.AuxNs2143.aux_le_lem_3350 h_step_2843 _)
  have aux_sym_8921 : ∀ c : ℝ, (submoduleDef_45 p _ (aux_sym_7932 p) 1 c).map D.algHomDef_34.toLinearMap ≤ submoduleDef_45 p _ (aux_sym_7932 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.aux_sym_6574 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B
        (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.algHomDef_34.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← h_step_2030] at h1
  have h2 := mul_le_mul' h_step_30039 (aux_sym_8921 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.aux_lem_19202,
    D.aux_lem_19202] at h2
  exact h2

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793

end
