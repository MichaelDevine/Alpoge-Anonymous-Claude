module

public import Proofs.Finset.FinsetCardSum56
public import Proofs.Finset.LogFinsetCard28
public import Proofs.Norm.NormFinsetCard5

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

private lemma aux_lem_24129 {z : ℕ} [Fact (2 ≤ z)] : aux_sym_10453 z (1 + 8) (Fin z × Fin 8) :=
  aux_sym_10453.fin.aux_decl_100 ((aux_sym_10453.aux_sym_2745 (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (AuxStruct77 D aux_sym_9860 × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : AuxStruct77 D aux_sym_9860)
def aux_decl_424 (j : Fin z) : aux_sym_6424 := fun b => ω (bit ((g, o), j) b)
def aux_sym_255 : aux_sym_2916 :=
  (auxDef_5647 (n · · ω) o g, fun row =>
    aux_sym_5 (aux_sym_4665 row (aux_sym_10091 (auxDef_5647 (n · · ω) o g)) fun j => aux_sym_293 (aux_decl_424 bit o ω g j)))
def aux_sym_8943 : ℕ :=
  aux_sym_5 fun j : Fin z => j < aux_sym_10091 (auxDef_5647 (n · · ω) o g) ∧ (aux_sym_293 (aux_decl_424 bit o ω g j)).isRight

variable {n} {Γ : aux_sym_190 (Fin z) z}
lemma card_lem_80 (hn : ∀ k o, aux_sym_3631 Γ c (n k o)) :
    aux_sym_3631 Γ (card (AuxStruct77 D aux_sym_9860) * (14 * c + 1400 + 2) + (14 * c + 1400)) (aux_sym_255 n bit o) := by
  refine aux_sym_3631.aux_decl_151 fun g => ?_
  have hl := (hn (aux_sym_390 g) o).aux_sym_352 (hn (aux_decl_150 g) o)
  refine ((hl.aux_sym_352 (aux_sym_3631.aux_decl_151 fun row : Bool => hl.card_lem_75 (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < aux_sym_10091 s ∧ t.2 < aux_sym_3695 row (aux_sym_293 b))
    aux_lem_24129)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def aux_sym_3674 (π : D → Equiv.Perm X) (cl : aux_sym_2821 D aux_sym_9860 → Bool → Fin 𝒜.z → Λ)
    (n : aux_sym_2821 D aux_sym_9860 → X → (R → F) → ℕ) (bit : (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418)
    (ω : R → F) (a : X × aux_sym_1288 D aux_sym_9860 → Λ → 𝒜.W) : aux_sym_7418 :=
  aux_sym_294 (aux_sym_5108 π cl (n · · ω) a) * ∏ g, ∏ o, aux_sym_502 (𝓦 := 𝒜.auxDef_573) ψ (aux_sym_10091 (auxDef_5647 (n · · ω) o g))
    (aux_sym_4544 cl g (auxDef_5647 (n · · ω) o g)) (fun j => aux_sym_293 (aux_decl_424 bit o ω g j))
    (∀ j : Fin 𝒜.z, auxDef_501 (j < aux_sym_10091 (auxDef_5647 (n · · ω) o g)) (aux_decl_424 bit o ω g j))
    fun v => a (auxDef_13035 π g v o)

abbrev aux_sym_10838 {U : Type} (aux_sym_5829 : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma aux_decl_412 {aux_sym_5829 : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418}
    (ok : 𝒜.AuxNs149) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, AuxNs2322 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × aux_sym_1288 D aux_sym_9860) * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb) (h3 : card ((AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V fun ω (a : X × aux_sym_1288 D aux_sym_9860 → Λ → 𝒜.W) =>
      aux_sym_294 (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (aux_sym_9551 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (aux_sym_9551 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', AuxNs62 𝒜.P (𝒜.k + 1) 𝒜.f (aux_sym_10838 (U := (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) aux_sym_5829 (𝒜.P.i₀ + 𝒜.k)) V' ∧
      AuxStruct23 (𝒜.next 1) c N (aux_sym_8606 𝒜.σ₁ (aux_sym_10838 aux_sym_5829 (𝒜.P.i₀ + 𝒜.k))) V'
        (aux_sym_3674 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := AuxStruct23.aux_sym_302 (U := (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) ok hk hR
    (fun κ => aux_sym_5108 π cl (n · · κ)) _
    (fun κ a u => aux_sym_6249 (fun s => ψ s (aux_sym_4681 π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < aux_sym_10091 (auxDef_5647 (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact aux_lem_13648 (hψ _)) (fun _ _ _ => sum_eq_lem_796)
    (fun _ _ _ _ => aux_eq_zero_lem_635) h1 h2 h3 (h.congr fun ω a => by
      rw [prod_eq_lem_128, aux_eq_lem_2442]; exact (aux_eq_lem_4920 (aux_iff_lem_1879 (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [aux_sym_3674, Fintype.prod_prod_type (α₁ := AuxStruct77 D aux_sym_9860 × X),
    Fintype.prod_prod_type (α₁ := AuxStruct77 D aux_sym_9860)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (prod_lt_lem_2 (𝓦 := 𝒜.auxDef_573) _).symm

variable {bit : (AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma aux_sym_9824 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : AuxStruct77 D aux_sym_9860) :
    aux_sym_10091 (aux_sym_255 (z := z) n bit o ω g).1 * 4 ≤ n (aux_sym_390 g) o ω :=
  (aux_le_lem_8334 o g).1

lemma lt_of_option_lem_8 (A : aux_sym_4547 𝒜.W) (o : X) (hμ : aux_sym_3631 𝒜.Γ c₁ (aux_sym_255 n bit o)) (g : AuxStruct77 D aux_sym_9860) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    aux_sym_3631 𝒜.Γ (19 * c₁ + 6000) fun ω => optionDef_76 (𝓦 := 𝒜.auxDef_573) A (!opt (aux_sym_255 n bit o ω))
      (aux_sym_10091 (auxDef_5647 (n · · ω) o g)) (aux_sym_4544 cl g (auxDef_5647 (n · · ω) o g)) (fun j => aux_sym_293 (aux_decl_424 bit o ω g j))
      (∀ j : Fin 𝒜.z, auxDef_501 (j < aux_sym_10091 (auxDef_5647 (n · · ω) o g)) (aux_decl_424 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.card_lem_75 (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ auxDef_501 (j < aux_sym_10091 (μ g).1) b) aux_sym_10453.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (aux_sym_294 (m = 0) : aux_sym_7418)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact aux_eq_lem_4920 (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((aux_sym_3631.aux_decl_151 fun i : Fin 8 => hμ.card_lem_75 (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < aux_sym_10091 (μ g).1 ∧ t.2 < aux_sym_3695 (!opt μ) (aux_sym_293 b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    aux_lem_24129).aux_sym_352 hμ).aux_sym_352
    (aux_sym_3631.aux_decl_658 fun b => bit ((g, o), j) b)).map (fun x =>
      auxDef_7508 (𝓦 := 𝒜.auxDef_573) A (!opt x.1.2) (aux_sym_10091 (x.1.2 g).1) (aux_sym_4544 cl g (x.1.2 g).1) v j (aux_sym_293 x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [optionDef_76, Option.elim]
  congr 1
  funext i
  unfold aux_sym_332
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma aux_sym_243 {A : aux_sym_4547 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → aux_sym_7418}
    (hA : ∀ row s side, 𝒜.aux_sym_6738 _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (auxDef_9173 row side p.1) p.2) θ))
    (hμ : ∀ o, aux_sym_3631 𝒜.Γ c₁ (aux_sym_255 n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : AuxStruct23 𝒜 c N G V (aux_sym_3674 π cl n bit ψ)) :
    AuxStruct23 𝒜 (c + card (AuxStruct77 D aux_sym_9860 × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (AuxStruct77 D aux_sym_9860) * card X)) G V
      fun ω a => aux_sym_294 (auxDef_7344 π cl (n · · ω) (aux_sym_255 n bit · ω) (fun o => opt (aux_sym_255 n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : aux_sym_10453 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold aux_sym_10453
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (AuxStruct23.aux_sym_2256 (((aux_sym_10453.aux_sym_2745 Bool).mono (show card Bool ≤ 2 by simp)).aux_decl_100 aux_sym_10453.fin) hC (auxDef_13035 π)
    (aux_injective_lem_247 π) (fun g o v u =>
      ((hμ o).map fun μ => auxDef_2216 (aux_sym_10091 (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => lt_of_option_lem_8 A o (hμ o) g v)
    (fun g o ω => of_sum_prod_lem (hA _) (hψ _) (by
      show 8 * aux_sym_10091 (aux_sym_255 n bit o ω g).1 ≤ _; have := aux_sym_9824 n bit ω o g; have := hn (aux_sym_390 g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (aux_eq_lem_2442 _ _).symm
  calc _ ≤ ∑ g : AuxStruct77 D aux_sym_9860, ∑ o, (13 * n (aux_sym_390 g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := aux_sym_9824 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sum_eq_lem_170] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma card_lem_67 {μ : X → (R → F) → AuxStruct77 D aux_sym_9860 → aux_sym_2916} {op : X → (R → F) → Bool}
    (hn : ∀ k o, aux_sym_3631 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, aux_sym_3631 𝒜.Γ c₁ (μ o)) (ho : ∀ o, aux_sym_3631 𝒜.Γ c₁ (op o))
    (q p o) :
    aux_sym_3631 𝒜.Γ (card (aux_sym_941 D aux_sym_9860) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((aux_sym_3631.aux_decl_151 fun k' : aux_sym_941 D aux_sym_9860 => hn k' o).aux_sym_352 (ho o)).aux_sym_352 (ho (π k.1.1 o))).map
      fun x => auxDef_6791 cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).aux_sym_352 (ho o)).map fun x => auxDef_14153 cl x.1 x.2 g p).mono ?_
    omega

lemma aux_sym_4661 {μ : X → (R → F) → AuxStruct77 D aux_sym_9860 → aux_sym_2916} {op : X → (R → F) → Bool} (ho : ∀ o, aux_sym_3631 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = auxDef_5647 (n · · ω) o g)
    (h : AuxStruct23 𝒜 c N G V fun ω a => aux_sym_294 (auxDef_7344 π cl (n · · ω) (μ · ω) (op · ω) a)) :
    AuxStruct23 𝒜 (card (aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → aux_sym_2554 D aux_sym_9860 Λ 𝒜.z → 𝒜.W) =>
      aux_sym_294 (∀ q o p (j : Fin 𝒜.z), j < (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (aux_sym_4233 π q (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (aux_sym_4233 π q (aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((aux_sym_2926 π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (AuxStruct23.aux_sym_195 h (fun ω x => auxDef_106 π (op x.1 ω) x) (fun y => ((aux_decl_35 π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [auxDef_106]) fun y => (ho _).map fun b => auxDef_106 π b _ = y).congr fun ω a =>
      aux_eq_lem_4920 (aux_iff_lem_437 (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {aux_sym_5829 : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma aux_lem_33467 (h : aux_sym_8606 σ (aux_sym_10838 aux_sym_5829 i) ω) : aux_sym_8606 σ aux_sym_5829 fun r => ω (.inl r) := aux_sym_8606.aux_lem_60 h
lemma aux_le_lem_3735 (h : aux_sym_8606 σ (aux_sym_10838 aux_sym_5829 i) ω) (b : Bool) :
    aux_sym_5 (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma aux_le_lem_6891 {σ : ℕ} {ω : R → F} (h : ∀ b, aux_sym_5 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, aux_sym_8943 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, aux_sym_5 (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [sum_eq_lem_362, Fintype.sum_prod_type (α₁ := AuxStruct77 D aux_sym_9860), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, aux_sym_5 fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((aux_lem_21254 (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((aux_sym_3424 (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (sum_eq_lem_362 _))
          exact (aux_eq_lem_12511 hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma card_sum_le_lem_55 {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, aux_sym_5 (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((aux_sym_2926 π cl (n · · ω) (aux_sym_255 n bit · ω) (fun o => opt (aux_sym_255 n bit o ω)) q p o).aux_decl_88 : ℝ))
      ^ 2 / aux_sym_199 q ≤
      (1 + δ) * (Ψ / 640 + card (AuxStruct77 D aux_sym_9860) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (aux_sym_8943 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast aux_le_lem_6891 h
  rw [sum_comm] at hΨ ⊢
  simp only [sum_lem_24]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860)) +
          (1 + δ⁻¹) * ∑ g, (aux_sym_8943 n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := card_sum_le_lem_75 hδ (aux_sym_255 n bit o ω) (aux_sym_8943 n bit o ω) fun g =>
          aux_le_lem_9857 (by have := aux_sym_9824 n bit ω o g; have := hn (aux_sym_390 g) o; omega) _
        rw [sum_eq_lem_170]
        simp only [aux_sym_255, auxDef_5647] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : aux_sym_941 D aux_sym_9860) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
