module

public import Proofs.Finset.FinsetCardSum
public import Proofs.Finset.LogFinsetCard
public import Proofs.Norm.NormFinsetCard

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : AuxNs6218} {D aux_sym_9860 X Λ R : Type} [Fintype D] [Fintype aux_sym_9860] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : aux_sym_2821 D aux_sym_9860 → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : aux_sym_2821 D aux_sym_9860 → X → (R → F) → ℕ} {V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418}

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (AuxStruct77 D aux_sym_9860 × X) × Fin z → Bool ⊕ Unit → R) (o : X) (ω : R → F) (g : AuxStruct77 D aux_sym_9860)
def aux_decl_424 (j : Fin z) : aux_sym_6424 := fun b => ω (bit ((g, o), j) b)
def aux_sym_255 : aux_sym_2916 :=
  (auxDef_5647 (n · · ω) o g, fun row => aux_sym_5 (aux_sym_4665 row (aux_sym_10091 (auxDef_5647 (n · · ω) o g)) fun j => aux_sym_293 (aux_decl_424 bit o ω g j)))
def aux_sym_8943 : ℕ := aux_sym_5 fun j : Fin z => j < aux_sym_10091 (auxDef_5647 (n · · ω) o g) ∧ (aux_sym_293 (aux_decl_424 bit o ω g j)).isRight

variable {n} {Γ : aux_sym_190 (Fin z) z}
lemma card_lem_80 (hn : ∀ k o, aux_sym_3631 Γ c (n k o)) :
    aux_sym_3631 Γ (card (AuxStruct77 D aux_sym_9860) * (14 * c + 1400 + 2) + (14 * c + 1400)) (aux_sym_255 n bit o) := by
  refine aux_sym_3631.aux_decl_151 fun g => ?_
  have len : aux_sym_3631 Γ _ fun ω => auxDef_5647 (n · · ω) o g := (hn (aux_sym_390 g) o).aux_sym_352 (hn (aux_decl_150 g) o)
  exact (len.aux_sym_352 (aux_sym_3631.aux_decl_151 fun row => len.card_lem_75 (fun t : Fin z × Fin 8 => bit ((g, o), t.1))
    (fun t s b => t.1 < aux_sym_10091 s ∧ t.2 < aux_sym_3695 row (aux_sym_293 b)) (aux_sym_10453.fin.aux_decl_100 (aux_sym_10453.aux_sym_2745 _)))).mono (by simp; omega)
end data

def aux_sym_3674 (π : D → Equiv.Perm X) (cl : aux_sym_2821 D aux_sym_9860 → Bool → Fin 𝒜.z → Λ) (n : aux_sym_2821 D aux_sym_9860 → X → (R → F) → ℕ)
    (bit : (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z → Bool ⊕ Unit → R) (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418)
    (ω : R → F) (a : X × aux_sym_1288 D aux_sym_9860 → Λ → 𝒜.W) : aux_sym_7418 :=
  aux_sym_294 (aux_sym_5108 π cl (n · · ω) a) * ∏ g, ∏ o, aux_sym_502 (𝓦 := 𝒜.auxDef_573) ψ (aux_sym_10091 (auxDef_5647 (n · · ω) o g))
    (aux_sym_4544 cl g (auxDef_5647 (n · · ω) o g)) (fun j => aux_sym_293 (aux_decl_424 bit o ω g j))
    (∀ j : Fin 𝒜.z, auxDef_501 (j < aux_sym_10091 (auxDef_5647 (n · · ω) o g)) (aux_decl_424 bit o ω g j)) fun v => a (auxDef_13035 π g v o)

abbrev aux_sym_10838 {U : Type} (aux_sym_5829 : R → Option (ℕ × Bool)) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma aux_decl_412 {aux_sym_5829 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418} (ok : 𝒜.AuxNs149)
    (hk : 𝒜.k < 𝒜.km) (hψ : ∀ x, AuxNs2322 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × aux_sym_1288 D aux_sym_9860) * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb) (h3 : card ((AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V fun ω (a : X × aux_sym_1288 D aux_sym_9860 → Λ → 𝒜.W) => aux_sym_294 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
      a (aux_sym_9551 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
        a (aux_sym_9551 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', AuxNs62 𝒜.P (𝒜.k + 1) 𝒜.f (aux_sym_10838 (U := (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) aux_sym_5829 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      AuxStruct23 (𝒜.next 1) c N (aux_sym_8606 𝒜.σ₁ (aux_sym_10838 aux_sym_5829 (𝒜.P.i₀ + 𝒜.k))) V'
        (aux_sym_3674 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r)) (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hV, hS⟩ := AuxStruct23.aux_sym_302 (U := (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) (B := Unit) ok hk hR
    (fun κ a => aux_sym_5108 π cl (n · · κ) a) _
    (fun κ a u => aux_sym_6249 (ψ · (aux_sym_4681 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < aux_sym_10091 (auxDef_5647 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => aux_sym_7898 (ψ · (aux_sym_4681 π cl (n · · κ) a u.1.1 u.1.2 u.2)) (u.2 < aux_sym_10091 (auxDef_5647 (n · · κ) u.1.2 u.1.1)))
    (fun κ a u => aux_lem_13648 (ok.1 ▸ hψ _)) (fun κ a u => sum_eq_lem_796) (fun κ a u b => aux_eq_zero_lem_635) h1 h2 h3
    (h.congr fun κ a => by rw [prod_eq_lem_128, aux_eq_lem_2442]; exact (aux_eq_lem_4920 (aux_iff_lem_1879 (hn · · κ) a)).symm)
  refine ⟨V', hV, hS.congr fun ω a => ?_⟩
  rw [aux_sym_3674, Fintype.prod_prod_type (α₁ := AuxStruct77 D aux_sym_9860 × X), Fintype.prod_prod_type (α₂ := X)]
  exact congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_lt_lem_2 _).symm)

variable {bit : (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

lemma lt_of_option_lem_8 (A : aux_sym_4547 𝒜.W) (o : X) (hμ : aux_sym_3631 𝒜.Γ c₁ (aux_sym_255 n bit o)) (g : AuxStruct77 D aux_sym_9860) (v : Fin 4) (j : Option (Fin 𝒜.z)) :
    aux_sym_3631 𝒜.Γ (19 * c₁ + 6000) fun ω => optionDef_76 (𝓦 := 𝒜.auxDef_573) A (!opt (aux_sym_255 n bit o ω)) (aux_sym_10091 (auxDef_5647 (n · · ω) o g))
      (aux_sym_4544 cl g (auxDef_5647 (n · · ω) o g)) (fun j => aux_sym_293 (aux_decl_424 bit o ω g j))
      (∀ j : Fin 𝒜.z, auxDef_501 (j < aux_sym_10091 (auxDef_5647 (n · · ω) o g)) (aux_decl_424 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine (((hμ.card_lem_75 (fun j => bit ((g, o), j)) (fun j s b => ¬ auxDef_501 (j < aux_sym_10091 (s g).1) b) aux_sym_10453.fin).map
      fun m _ => aux_sym_294 (m = 0)).mono (by simp; omega)).congr fun ω => ?_
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left, not_not]; rfl
  · have aux_sym_7738 := aux_sym_3631.aux_decl_151 fun i : Fin 8 => hμ.card_lem_75 (fun t : Fin 𝒜.z × Fin 8 => bit ((g, o), t.1))
      (fun t s b => (t.1 < aux_sym_10091 (s g).1 ∧ t.2 < aux_sym_3695 (!opt s) (aux_sym_293 b)) ∧
        Fintype.equivFin _ t < Fintype.equivFin _ (j, i)) (aux_sym_10453.fin.aux_decl_100 (aux_sym_10453.aux_sym_2745 _))
    refine ((((hμ.aux_sym_352 (aux_sym_3631.aux_decl_658 (bit ((g, o), j)))).aux_sym_352 aux_sym_7738).map fun s => auxDef_7508 (𝓦 := 𝒜.auxDef_573) A (!opt s.1.1)
      (aux_sym_10091 (s.1.1 g).1) (aux_sym_4544 cl g (s.1.1 g).1) v j (aux_sym_293 s.1.2) s.2).mono (by simp; omega)).congr fun ω => ?_
    simp only [optionDef_76, Option.elim, aux_sym_332, ← aux_eq_lem_13941]; rfl

lemma aux_sym_243 {A : aux_sym_4547 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418} (hA : ∀ row s side, 𝒜.aux_sym_6738 _ (A row s side))
    (hψ : ∀ row s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hμ : ∀ o, aux_sym_3631 𝒜.Γ c₁ (aux_sym_255 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : AuxStruct23 𝒜 c N G V (aux_sym_3674 π cl n bit ψ)) :
    AuxStruct23 𝒜 (c + card (AuxStruct77 D aux_sym_9860 × Fin 4) + (19 * c₁ + 6000) + 3 + 2) (N + (13 * B + 4 * card (AuxStruct77 D aux_sym_9860) * card X)) G V
      fun ω a => aux_sym_294 (auxDef_7344 π cl (n · · ω) (aux_sym_255 n bit · ω) (fun o => opt (aux_sym_255 n bit o ω)) a) := by
  refine (AuxStruct23.aux_sym_2256 (aux_sym_6097 := fun ω a => aux_sym_294 (aux_sym_5108 π cl (n · · ω) a)) ((aux_sym_10453.aux_sym_2745 Bool).aux_decl_100 aux_sym_10453.fin) ?_ (auxDef_13035 π) (aux_injective_lem_247 π)
    (fun g o v u => ?_) (fun g o => lt_of_option_lem_8 A o (hμ o) g)
    (fun g o ω => of_sum_prod_lem (𝓦 := 𝒜.auxDef_573) (hA _) (hψ _) ?_ _ _ _) (fun ω hω => ?_) h).congr fun ω a => (aux_eq_lem_2442 ..).symm
  · have := 𝒜.hz.out; simp [aux_sym_10453]; nlinarith [sq_nonneg 𝒜.z]
  · exact ((hμ o).map fun s => auxDef_2216 (aux_sym_10091 (s g).1) ((s g).2 !opt s) v u).mono (by omega)
  · have := aux_le_lem_8334 (n := (n · · ω)) o g; have := hn (aux_sym_390 g) o ω; omega
  · have h1 : ∑ g, ∑ o, n (aux_sym_390 g) o ω ≤ B := le_trans (by rw [sum_eq_lem_170]; omega) (hB ω hω)
    have h2 : ∑ g, ∑ o, aux_sym_10091 (auxDef_5647 (n · · ω) o g) * 4 ≤ ∑ g, ∑ o, n (aux_sym_390 g) o ω :=
      sum_le_sum fun g _ => sum_le_sum fun o _ => (aux_le_lem_8334 (n := (n · · ω)) o g).1
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, smul_eq_mul] at h2 ⊢
    nlinarith

lemma card_lem_67 {μ : X → (R → F) → AuxStruct77 D aux_sym_9860 → aux_sym_2916} {op : X → (R → F) → Bool} (hn : ∀ k o, aux_sym_3631 𝒜.Γ c₁ (n k o))
    (hμ : ∀ o, aux_sym_3631 𝒜.Γ c₁ (μ o)) (ho : ∀ o, aux_sym_3631 𝒜.Γ c₁ (op o)) (q p o) :
    aux_sym_3631 𝒜.Γ (card (aux_sym_941 D aux_sym_9860) * (c₁ + 2) + 3 * c₁ + 4) fun ω => aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · exact (((aux_sym_3631.aux_decl_151 fun k : aux_sym_941 D aux_sym_9860 => hn k o).aux_sym_352 ((ho o).aux_sym_352 (ho (π k.1.1 o)))).mono (by omega)).map
      fun s => auxDef_6791 cl s.1 s.2.1 s.2.2 k p
  · exact (((hμ o).aux_sym_352 (ho o)).mono (by omega)).map fun s => auxDef_14153 cl s.1 s.2 g p

lemma aux_sym_4661 {μ : X → (R → F) → AuxStruct77 D aux_sym_9860 → aux_sym_2916} {op : X → (R → F) → Bool} (ho : ∀ o, aux_sym_3631 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = auxDef_5647 (n · · ω) o g)
    (h : AuxStruct23 𝒜 c N G V fun ω a => aux_sym_294 (auxDef_7344 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    AuxStruct23 𝒜 (card (aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) + c + 2 * c₁ + 414) N G V fun ω (a : X → aux_sym_2554 D aux_sym_9860 Λ 𝒜.z → 𝒜.W) =>
      aux_sym_294 (∀ q o p (j : Fin 𝒜.z), j < (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (aux_sym_4233 π q (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (aux_sym_4233 π q (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) :=
  (h.aux_sym_195 (fun ω x => auxDef_106 π (op x.1 ω) x) (fun y => ((aux_decl_35 π y.2.2)⁻¹ y.1, y.2.1)) (fun _ _ => by simp [auxDef_106])
    fun y => (ho ((aux_decl_35 π y.2.2)⁻¹ y.1)).map fun s => auxDef_106 π s ((aux_decl_35 π y.2.2)⁻¹ y.1, y.2.1) = y).congr
    fun ω a => aux_eq_lem_4920 (aux_iff_lem_437 (hμ · ω) a)

section good
variable {U : Type} [Fintype U] {aux_sym_5829 : R → Option (ℕ × Bool)} {i σ : ℕ} {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma aux_lem_33467 (h : aux_sym_8606 σ (aux_sym_10838 aux_sym_5829 i) ω) : aux_sym_8606 σ aux_sym_5829 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)
lemma aux_le_lem_3735 (h : aux_sym_8606 σ (aux_sym_10838 aux_sym_5829 i) ω) (b : Bool) : aux_sym_5 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, b))
end good

lemma aux_le_lem_6891 {σ : ℕ} {ω : R → F} (h : ∀ b, aux_sym_5 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, aux_sym_8943 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have one : ∀ o g, aux_sym_8943 n bit o ω g ≤ ∑ b, aux_sym_5 fun j => ω (bit ((g, o), j) (.inl b)) = 1 := fun o g => by
    simp only [aux_sym_8943, sum_eq_lem_83, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h0 h1 h2 <;> first | omega | exact absurd (aux_eq_lem_12511 h0.2) (by simp [aux_decl_424, *])
  have all : ∑ o, ∑ g, aux_sym_8943 n bit o ω g ≤ 2 * σ := calc
    _ ≤ ∑ b, aux_sym_5 fun u => ω (bit u (.inl b)) = 1 := by
      simp only [sum_eq_lem_362 (α := AuxStruct77 D aux_sym_9860 × X), Fintype.sum_prod_type (α₂ := X)]
      rw [sum_comm, sum_comm (γ := Bool)]
      exact sum_le_sum fun g _ => by rw [sum_comm]; exact sum_le_sum fun o _ => one o g
    _ ≤ 2 * σ := by simpa [two_mul] using add_le_add (h true) (h false)
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * aux_sym_8943 n bit o ω g := sum_le_sum fun o _ => sum_le_sum fun g _ => by
        rw [sq]; exact Nat.mul_le_mul_right _ ((aux_lem_21254 fun _ _ => trivial).trans (by simp))
    _ ≤ _ := by simp only [← mul_sum]; nlinarith

lemma card_sum_le_lem_55 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, aux_sym_5 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((aux_sym_2926 π cl (n · · ω) (aux_sym_255 n bit · ω) (fun o => opt (aux_sym_255 n bit o ω)) q p o).aux_decl_88 : ℝ)) ^ 2 / aux_sym_199 q ≤
      (1 + δ) * (Ψ / 640 + card (AuxStruct77 D aux_sym_9860) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have node : ∀ o, ∑ q, (∑ p, ((aux_sym_2926 π cl (n · · ω) (aux_sym_255 n bit · ω) (fun o => opt (aux_sym_255 n bit o ω)) q p o).aux_decl_88 : ℝ)) ^ 2 /
      aux_sym_199 q ≤ (1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860)) +
        (1 + δ⁻¹) * ∑ g, (aux_sym_8943 n bit o ω g : ℝ) ^ 2 := fun o => by
    have h1 := card_sum_le_lem_75 hδ (aux_sym_255 n bit o ω) (aux_sym_8943 n bit o ω) fun g =>
      aux_le_lem_9857 (c := aux_sym_10091 (auxDef_5647 (n · · ω) o g))
        (by have := aux_le_lem_8334 (n := (n · · ω)) o g; have := hn (aux_sym_390 g) o; omega) _
    have h2 : 0 ≤ δ * ∑ k : aux_sym_941 D aux_sym_9860, (n k o ω : ℝ) ^ 2 := by positivity
    rw [sum_lem_24, sum_eq_lem_170]
    simp only [aux_sym_255, auxDef_5647] at h1 ⊢
    linarith
  have aux_sym_3750 : ∑ o, ∑ g, (aux_sym_8943 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast aux_le_lem_6891 h
  rw [sum_comm] at hΨ ⊢
  refine (sum_le_sum fun o _ => node o).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_comm (card X : ℝ)]
  gcongr

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
