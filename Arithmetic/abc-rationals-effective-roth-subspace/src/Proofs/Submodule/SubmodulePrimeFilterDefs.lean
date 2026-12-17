module
public import Proofs.Metric.ZmodPrimeDistNe
public import Proofs.Submodule.SubmodulePrimeFilter
import Proofs.Measure.MeasureSubmoduleZmodEq3
import Proofs.Measure.MeasureZmodPrime52

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

structure AuxNs149 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : aux_sym_8188 p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < integralPrimeNnrealDef p γ γ

namespace aux_sym_10109
variable (S : aux_sym_10109 D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def finsetDef_187 (m d : ℕ) : W.M.F :=
  aux_sym_4518 (Finset.range d) (fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) ⊞₂
    lam • finsetDef_215 W (finsetDef_233 (p ^ (m + 1)) ι d)

open Classical in
def aux_sym_10683 (N : aux_sym_10453 p m) : W.M.F :=
  if N.FG then S.aux_sym_10777 γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → aux_sym_253 l ∈ N then S.aux_sym_10777 γ ι (N ⊓ low p m h.choose) ⊞₂ S.finsetDef_187 γ lam ι m h.choose else 0

variable {γ lam ι} {N C : aux_sym_10453 p m} {d : ℕ}
theorem aux_eq_lem_9022 (h : N.FG) : S.aux_sym_10683 γ lam ι N = S.aux_sym_10777 γ ι N := ite_eq_left h

variable [W.IsDense] (ok : AuxNs149 p γ lam)
include ok

open aux_sym_7945 MeasureSubmoduleNs3

omit ok in
private theorem finset_lem_22 (hγ : aux_sym_8188 p γ) (m d : ℕ) :
    AuxNs3846 (aux_sym_4518 (Finset.range d) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) ∧
      aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (aux_sym_4518 (Finset.range d) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) :=
  finset_lem_12 (fun l => aux_lem_6079 S hγ (aux_lem_19671 l) lam) d

private theorem finset_le_lem_4 (m d : ℕ) : aux_sym_6440.aux_sym_9799 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) ∧
    AuxNs3846 (S.finsetDef_187 γ lam ι m d) ∧ AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) (S.finsetDef_187 γ lam ι m d) ∧
    ∀ u, AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) u → lam * aux_sym_6129 u (aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d))) ≤
      aux_sym_6129 u (S.aux_sym_10777 γ ι (low p m d)) +
        aux_sym_6129 u (aux_sym_4518 (Finset.range d) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) →
      aux_sym_6440.AuxNs5301 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.finset_lem_22 (lam := lam) (ι := ι) ok.pf m d
  have := le_of_nnreal_lem_63 (B := .aux_decl_51 (finsetDef_233 (p ^ (m + 1)) ι d)) ⟨cN, iff_of_finset_lem_63.2 (cF.aux_sym_7447 (of_finset_lem_354 _))⟩
    (iff_of_finset_lem_63.2 (aux_lem_9831 S ok.pf le_rfl)) (finset_lem_86 S ok.pf ok.le d)
  simpa only [finsetDef_187, eq_of_finset_lem_362, iff_of_finset_lem_63, eq_of_finset_lem_440] using this

theorem aux_lem_12406 (m d : ℕ) : aux_sym_6440.aux_sym_9799 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) ∧ AuxNs3846 (S.finsetDef_187 γ lam ι m d) ∧
    AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) (S.finsetDef_187 γ lam ι m d) :=
  (S.finset_le_lem_4 ok m d).imp_right fun h => h.imp_right And.left

theorem aux_lem_19596 (h : N ≤ low p m d) :
    aux_sym_6440.AuxNs5301 (S.aux_sym_10777 γ ι (low p m d)) (S.finsetDef_187 γ lam ι m d) (S.aux_sym_10777 γ ι N) := by
  refine (S.finset_le_lem_4 ok m d).2.2.2 _ (aux_lem_9831 S ok.pf h) ?_
  rw [aux_sym_876, S.aux_eq_lem_3090 ok.pf h, S.eq_of_nnreal_lem_539 ok.pf ok.pf h, ← mul_assoc, ← aux_eq_lem_11541 ok.pf ok.le, add_mul]
  exact add_le_add_right (finset_le_lem_21 S ok.pf h) _

private theorem aux_lem_6889 (h : aux_sym_253 d ∈ C) : S.aux_sym_10777 γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.finsetDef_187 γ lam ι m (d + 1) =
    S.aux_sym_10777 γ ι (C ⊓ low p m d) ⊞₂ S.finsetDef_187 γ lam ι m d := by
  have h_step_38134 := of_zmod_lem_14 S ok.pf ok.le (aux_lem_19671 (ι := ι) (m := m) d)
  have f₁ := aux_lem_26873 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.finset_lem_22 (lam := lam) (ι := ι) ok.pf m d).2
  have h_step_6862 := aux_lem_9831 (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have h_step_24966 := (S.finset_lem_22 (lam := lam) (ι := ι) ok.pf m (d + 1)).2.aux_sym_7447 (of_finset_lem_354 _)
  have flat : AuxNs3828 (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) :=
    aux_lem_18019 (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _) fun l _ => aux_lem_6079 S ok.pf (aux_lem_19671 l) lam
  have h_step_49907 := (((aux_lem_5172 _).1.box _ f₁ _ f₂).aux_sym_7447 (of_finset_lem_354 _)).mono
    ((aux_eq_lem_1648 _ d).ge.trans' Finset.subset_union_left)
  have h_step_51182 := ((of_finset_lem_31 _).1.smul lam _ ((aux_sym_9660 (W := W) ⟨_, of_finset_lem_354 _⟩).aux_sym_7447 (of_finset_lem_354 _))).mono
    ((aux_eq_lem_1648 (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [finsetDef_187, finsetDef_187, eq_of_nnreal_finset_lem_4 h_step_6862 h_step_24966, eq_of_nnreal_finset_lem_4 (f₁.aux_sym_7447 (of_finset_lem_354 _)) (f₂.aux_sym_7447 (of_finset_lem_354 _)),
    aux_eq_lem_14034 h, aux_eq_lem_11531 S ok.pf inf_le_right, Finset.range_add_one, flat.aux_lem_218 Finset.notMem_range_self,
    (dist_eq_lem_155 (aux_lem_6768 d) h_step_38134.aux_sym_3123 h_step_38134.aux_sym_4151 h_step_38134.box h_step_38134.fix h_step_38134.fix' f₁ f₂).2.2,
    S.aux_eq_lem_2323 ok.pf ok.le (aux_lem_19671 d), aux_eq_lem_5390, aux_sym_7494 (lam • aux_sym_9505 W _), ← eq_of_nnreal_finset_lem_4 h_step_49907 h_step_51182, ← aux_sym_7451,
    aux_eq_lem_1648, ← aux_eq_lem_14088 (aux_lem_31894 _ d)]

private theorem aux_lem_25021 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.aux_sym_10777 γ ι (C ⊓ low p m d') ⊞₂ S.finsetDef_187 γ lam ι m d' = S.aux_sym_10777 γ ι (C ⊓ low p m d) ⊞₂ S.finsetDef_187 γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.aux_lem_6889 ok (h d' hd), ih]

theorem aux_eq_lem_11996 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) :
    S.aux_sym_10683 γ lam ι C = S.aux_sym_10777 γ ι (C ⊓ low p m d) ⊞₂ S.finsetDef_187 γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → aux_sym_253 l ∈ C := ⟨d, h⟩
  rw [aux_sym_10683, ite_eq_right (AuxNs3202.aux_lem_11666 (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.aux_lem_25021 ok ex.choose_spec (le_max_left _ d), S.aux_lem_25021 ok h (le_max_right _ d)]

theorem aux_exists_lem_338 (h : AuxNs3625 N) :
    AuxNs3846 (S.aux_sym_10683 γ lam ι N) ∧ ∃ d, AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) (S.aux_sym_10683 γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := aux_iff_lem_159.1 h
    rw [S.aux_eq_lem_9022 h]
    exact ⟨(S.aux_eq_lem_5915 ok.pf h).1, d, aux_lem_9831 S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨aux_sym_2786, aux_sym_3123, on⟩ := S.aux_lem_12406 (ι := ι) ok m d
    rw [S.aux_eq_lem_11996 ok hd]
    refine ⟨?_, d, (of_finset_lem_31 _).1.box _ (aux_lem_9831 S ok.pf inf_le_right) _ on⟩
    simpa using (of_nnreal_lem_262 aux_sym_2786 ⟨(S.aux_eq_lem_5915 ok.pf (aux_lem_15755 d)).1, _, aux_lem_9831 S ok.pf le_rfl⟩ ⟨aux_sym_3123, _, on⟩
      (S.aux_eq_lem_5915 ok.pf (aux_lem_31501 (aux_lem_15755 d) inf_le_right)).1 (S.aux_lem_19596 ok inf_le_right) 1).2

private theorem aux_eq_zero_lem_812 (m d : ℕ) : S.finsetDef_187 γ lam ι m d ⊞₂ S.aux_sym_10777 γ ι (low p m d) = 0 := (S.aux_lem_12406 ok m d).1.symm

private theorem aux_lem_15946 (h : N ≤ low p m d) :
    aux_sym_10020.aux_sym_5591 (S.finsetDef_187 γ lam ι m d) (S.aux_sym_10777 γ ι (low p m d)) (S.aux_sym_10777 γ ι N) :=
  ((S.aux_lem_12406 ok m d).1.aux_iff_lem_232.1 (S.aux_lem_19596 ok h)).symm

private theorem aux_eq_lem_16251 (h : N ≤ low p m d) : aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.finsetDef_187 γ lam ι m d) = -(integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥) := by
  rw [← S.eq_of_nnreal_lem_539 ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.aux_lem_15946 ok h)

omit ok [W.IsDense] in
private theorem aux_le_lem_4937 (hN : N.FG) (hC : AuxNs3202 C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → aux_sym_253 l ∈ C := by
  obtain ⟨d, hd⟩ := aux_iff_lem_159.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (aux_lem_16883 (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem aux_le_lem_2484 {C' : aux_sym_10453 p m} (hC : AuxNs3202 C) (hC' : AuxNs3202 C') :
    ∃ d, (∀ l, d ≤ l → aux_sym_253 l ∈ C) ∧ ∀ l, d ≤ l → aux_sym_253 l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem aux_eq_lem_4584 (hN : N.FG) (hC : AuxNs3202 C) :
    S.aux_sym_10683 γ lam ι N ⊞₂ S.aux_sym_10683 γ lam ι C = S.aux_sym_10683 γ lam ι (N ⊔ C) ⊞₂ S.aux_sym_10683 γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, aux_sym_3399⟩ := aux_le_lem_4937 hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.aux_eq_lem_9022 hN, S.aux_eq_lem_9022 (aux_lem_31501 hN inf_le_left), S.aux_eq_lem_11996 ok aux_sym_3399,
    S.aux_eq_lem_11996 ok fun l hl => Submodule.mem_sup_right (aux_sym_3399 l hl), sup_inf_assoc_of_le _ hd,
    ← aux_sym_10020.aux_sym_5591.aux_lem_58 (S.aux_eq_zero_lem_812 ok m d) (S.aux_lem_15946 ok hd) (S.aux_lem_15946 ok inf_le_right),
    S.aux_eq_lem_13564 ok.pf hN (aux_lem_31501 (aux_lem_15755 d) inf_le_right), inf, aux_sym_7494 (S.aux_sym_10777 γ ι (N ⊔ _)),
    aux_sym_10020.aux_sym_5591.aux_lem_58 (S.aux_eq_zero_lem_812 ok m d) (S.aux_lem_15946 ok (inf_le_left.trans hd)) (S.aux_lem_15946 ok sup), aux_sym_7494]

private theorem aux_eq_lem_16301 {C' : aux_sym_10453 p m} (hC : AuxNs3202 C) (hC' : AuxNs3202 C') :
    S.aux_sym_10683 γ lam ι C ⊞₂ S.aux_sym_10683 γ lam ι C' = S.aux_sym_10683 γ lam ι (C ⊔ C') ⊞₂ S.aux_sym_10683 γ lam ι (C ⊓ C') := by
  obtain ⟨d, aux_sym_3399, h_step_48504⟩ := aux_le_lem_2484 hC hC'
  have aux_sym_2786 := S.aux_eq_zero_lem_812 (ι := ι) ok m d
  have two : ∀ {A A' : aux_sym_10453 p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.aux_sym_10777 γ ι A ⊞₂ S.finsetDef_187 γ lam ι m d) ⊞₂ (S.aux_sym_10777 γ ι A' ⊞₂ S.finsetDef_187 γ lam ι m d) =
        (S.aux_sym_10777 γ ι A ⊞₂ S.aux_sym_10777 γ ι A') ⊞₂ (S.finsetDef_187 γ lam ι m d ⊞₂ S.finsetDef_187 γ lam ι m d) := fun hA hA' =>
    (DistNnrealNs3.aux_eq_lem_9461 aux_sym_2786 aux_sym_2786 (S.aux_lem_15946 ok hA) (S.aux_lem_15946 ok hA') (S.aux_lem_15946 ok hA) (S.aux_lem_15946 ok hA')
      (aux_lem_7677 aux_sym_2786)).symm
  rw [S.aux_eq_lem_11996 ok aux_sym_3399, S.aux_eq_lem_11996 ok h_step_48504, S.aux_eq_lem_11996 ok fun l hl => Submodule.mem_sup_left (aux_sym_3399 l hl),
    S.aux_eq_lem_11996 ok fun l hl => Submodule.mem_inf.2 ⟨aux_sym_3399 l hl, h_step_48504 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, aux_eq_lem_1667 aux_sym_3399 h_step_48504, inf_inf_distrib_right,
    S.aux_eq_lem_13564 ok.pf (aux_lem_31501 (aux_lem_15755 d) inf_le_right) (aux_lem_31501 (aux_lem_15755 d) inf_le_right)]

private theorem aux_sym_1507 (hN : N.FG) (hC : AuxNs3202 C) :
    aux_sym_6129 (S.aux_sym_10683 γ lam ι N) (S.aux_sym_10683 γ lam ι C) = -(integralPrimeNnrealDef p γ γ * auxDef_5109 N C) := by
  obtain ⟨d, hd, aux_sym_3399⟩ := aux_le_lem_4937 hN hC
  rw [S.aux_eq_lem_9022 hN, S.aux_eq_lem_11996 ok aux_sym_3399,
    aux_sym_10020.aux_sym_5591.aux_lem_27896 (S.aux_eq_zero_lem_812 ok m d) (S.aux_lem_15946 ok inf_le_right) (S.aux_lem_15946 ok hd), S.aux_eq_lem_16251 ok hd,
    S.aux_eq_lem_4492 ok.pf hN (aux_lem_31501 (aux_lem_15755 d) inf_le_right), aux_eq_lem_13282 hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem aux_sym_9702 {C' : aux_sym_10453 p m} (hC : AuxNs3202 C) (hC' : AuxNs3202 C') :
    aux_sym_6129 (S.aux_sym_10683 γ lam ι C) (S.aux_sym_10683 γ lam ι C') = integralPrimeNnrealDef p γ γ * auxDef_5109 ⊤ (C ⊔ C') := by
  obtain ⟨d, aux_sym_3399, h_step_48504⟩ := aux_le_lem_2484 hC hC'
  have aux_sym_2786 := S.aux_eq_zero_lem_812 (ι := ι) ok m d
  have fg : ∀ A : aux_sym_10453 p m, (A ⊓ low p m d).FG := fun _ => aux_lem_31501 (aux_lem_15755 d) inf_le_right
  have par : ∀ A : aux_sym_10453 p m, aux_sym_10020.aux_sym_5591 (S.finsetDef_187 γ lam ι m d) (S.aux_sym_10777 γ ι (low p m d)) (S.aux_sym_10777 γ ι (A ⊓ low p m d)) :=
    fun _ => S.aux_lem_15946 ok inf_le_right
  have self : aux_sym_6129 (S.finsetDef_187 γ lam ι m d) (S.finsetDef_187 γ lam ι m d) = integralPrimeNnrealDef p γ γ * auxDef_5109 (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (aux_lem_7677 aux_sym_2786), aux_sym_876, S.aux_eq_lem_16251 ok le_rfl, neg_neg]
  rw [S.aux_eq_lem_11996 ok aux_sym_3399, S.aux_eq_lem_11996 ok h_step_48504, aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786 (par C') ((par C).box aux_sym_2786 (aux_lem_7677 aux_sym_2786)),
    aux_sym_876, aux_sym_876 (_ ⊞₂ _), aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786 (par C) (par C'), aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786 (par C) (aux_lem_7677 aux_sym_2786),
    self, aux_sym_876 (S.finsetDef_187 γ lam ι m d), S.aux_eq_lem_16251 ok inf_le_right, S.aux_eq_lem_16251 ok inf_le_right,
    S.aux_eq_lem_4492 ok.pf (fg C') (fg C), aux_eq_lem_2746 fun l hl => Submodule.mem_sup_left (aux_sym_3399 l hl), aux_eq_lem_1667 aux_sym_3399 h_step_48504,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (aux_eq_lem_2468 (fg C) (fg C'))]
  ring

theorem aux_lem_12830 : AuxStruct90 m (integralPrimeNnrealDef p γ γ) (S.aux_sym_10683 γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.aux_eq_lem_9022 Submodule.fg_bot).trans (S.aux_eq_zero_lem_2078 ok.pf)
  top := by
    rw [S.aux_eq_lem_11996 ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.aux_lem_12406 ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.aux_eq_lem_9022 hN, S.aux_eq_lem_9022 hN', S.aux_eq_lem_9022 (hN.sup hN'), S.aux_eq_lem_9022 (aux_lem_31501 hN inf_le_left), S.aux_eq_lem_13564 ok.pf hN hN']
    · exact S.aux_eq_lem_4584 ok hN hN'
    · rw [aux_sym_7494, sup_comm, inf_comm, S.aux_eq_lem_4584 ok hN' hN]
    · exact S.aux_eq_lem_16301 ok hN hN'
  fld_1128 N N' hN hN' := by rw [S.aux_eq_lem_9022 hN, S.aux_eq_lem_9022 hN', S.aux_eq_lem_4492 ok.pf hN hN']
  aux_sym_1507 N C hN hC := S.aux_sym_1507 ok hN hC
  aux_sym_9702 C C' hC hC' := S.aux_sym_9702 ok hC hC'

end aux_sym_10109
end aux_sym_4249.AuxNs4096
