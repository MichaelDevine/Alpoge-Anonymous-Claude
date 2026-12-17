module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
namespace AuxNs1826
open aux_sym_4249 aux_sym_4249.aux_sym_1256 MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def zmodDef_51 (a : ZMod q) : ℕ := a.val % Ω / P

def zmodDef_262 (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def zmodDef_110 (a : ZMod q) (b : ZMod D) : ZMod D := b - ((zmodDef_51 P Ω a : ℕ) : ZMod D)

def aux_decl_164 (a : ZMod q) (b : ZMod D) : ℕ := P * (zmodDef_110 P Ω a b).val / Ω

def zmodDef_168 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((zmodDef_51 P Ω (zmodDef_262 P a b) : ℕ) : ZMod D)

def aux_sym_8606 (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ zmodDef_51 P Ω a ≤ b.val ∧ P ≤ P * (zmodDef_110 P Ω a b).val % Ω ∧
    b.val + zmodDef_51 P Ω (zmodDef_262 P a b) < D

def aux_decl_354 (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def aux_decl_16 (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def aux_decl_257 (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((aux_decl_16 P Ω c : ZMod q), aux_decl_16 P Ω c / Ω - 1 - c.2.1)

theorem aux_le_lem_3438 {n y : ℕ} (hP : 0 < P) (h_step_54887 : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have aux_sym_5369 := Nat.div_add_mod n Ω
  have aux_sym_4354 := Nat.div_add_mod (n % Ω) P
  have aux_sym_10335 : n % Ω % P < P := Nat.mod_lt _ hP
  have aux_sym_3149 := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have aux_sym_6763 : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ h_step_54887
  have aux_sym_8015 : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have h_step_37107 := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have h_step_51839 : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique h_step_54887).2 ⟨h1, h2⟩).1

theorem zmod_eq_lem_104 [NeZero q] [NeZero D] (hP : 0 < P) (h_step_54887 : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : aux_sym_8606 P Ω a b) :
    aux_decl_354 P Ω (a, aux_decl_164 P Ω a b) = (((zmodDef_262 P a b).val : ZMod P), (zmodDef_262 P a b).val / Ω, zmodDef_168 P Ω a b) ∧
      aux_decl_257 P Ω (((zmodDef_262 P a b).val : ZMod P), (zmodDef_262 P a b).val / Ω, zmodDef_168 P Ω a b) = (a, aux_decl_164 P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (zmodDef_262 P a b).val = a.val - P * b.val := by
    have h1 : zmodDef_262 P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold zmodDef_262
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have aux_sym_5826 : (zmodDef_110 P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : zmodDef_110 P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold zmodDef_110 zmodDef_51
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : zmodDef_51 P Ω (zmodDef_262 P a b) = (a.val - P * b.val) % Ω / P := by
    unfold zmodDef_51
    rw [hx]
  have hny : (zmodDef_168 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : zmodDef_168 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold zmodDef_168
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : aux_decl_164 P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold aux_decl_164
    rw [aux_sym_5826]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← aux_sym_5826]; exact hd
  obtain ⟨hV, hCA⟩ := aux_le_lem_3438 P Ω hP h_step_54887 ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = aux_sym_1878 at hV hny hs
  have aux_sym_3205 : a.val = aux_sym_1878 + P * b.val := by omega
  have aux_sym_10644 := Nat.div_add_mod aux_sym_1878 Ω
  have aux_sym_2402 := Nat.div_add_mod (aux_sym_1878 % Ω) P
  have aux_sym_10357 : aux_sym_1878 % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((aux_sym_1878 : ℕ) : ZMod P)
      rw [aux_sym_3205, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = aux_sym_1878 / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = zmodDef_168 P Ω a b
      have aux_sym_8386 : a.val - aux_sym_1878 / Ω * Ω = aux_sym_1878 % Ω % P + P * (aux_sym_1878 % Ω / P + b.val) := by
        have hmul : P * (aux_sym_1878 % Ω / P + b.val) = P * (aux_sym_1878 % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : aux_sym_1878 / Ω * Ω = Ω * (aux_sym_1878 / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, aux_sym_8386, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt aux_sym_10357, Nat.zero_add]
      unfold zmodDef_168
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : aux_sym_1878 - aux_sym_1878 / Ω * Ω = aux_sym_1878 % Ω := by
      have hcomm : aux_sym_1878 / Ω * Ω = Ω * (aux_sym_1878 / Ω) := Nat.mul_comm _ _
      omega
    have hle : aux_sym_1878 / Ω * Ω ≤ aux_sym_1878 := Nat.div_mul_le_self aux_sym_1878 Ω
    have hw : (((aux_sym_1878 : ℕ) : ZMod P) - ((aux_sym_1878 / Ω * Ω : ℕ) : ZMod P)).val = aux_sym_1878 % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have h_step_14939 : aux_decl_16 P Ω (((aux_sym_1878 : ℕ) : ZMod P), aux_sym_1878 / Ω, zmodDef_168 P Ω a b) = a.val := by
      unfold aux_decl_16
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + aux_sym_1878 % Ω / P) = P * b.val + P * (aux_sym_1878 % Ω / P) := Nat.mul_add _ _ _
      have hcomm : aux_sym_1878 / Ω * Ω = Ω * (aux_sym_1878 / Ω) := Nat.mul_comm _ _
      omega
    unfold aux_decl_257
    rw [h_step_14939, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - aux_sym_1878 / Ω = C
    omega

theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun ω hω => h ω hω)

theorem aux_le_lem_3054 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem card_le_of_finset_lem_41 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    aux_sym_297 (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [aux_sym_1069.aux_eq_lem_2616 hE p]
  unfold aux_sym_10343.aux_sym_297
  gcongr
  exact_mod_cast (@h _)

end AuxNs1826
end aux_sym_9833
