module

public import Proofs.Polynomial.PolyFinsetCoeffEqZero

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_86 (M : aux_sym_3844.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toAuxStruct26.subalgebraDef_25ˣ (aux_sym_86 M) where
  smul g w i := (w i).linearMapDef_4 g.1
  one_smul w := funext fun i => Sub.aux_eq_lem_13938 (w i)
  mul_smul g g' w := funext fun i => Sub.aux_eq_lem_2636 g.1 g'.1 (w i)

theorem aux_sym_86.aux_eq_lem_2 (g : M.toAuxStruct26.subalgebraDef_25ˣ) (w : aux_sym_86 M) (i : ℤ) : (g • w) i = (w i).linearMapDef_4 g.1 := rfl

theorem aux_sym_86.aux_eq_lem_17 {g : M.toAuxStruct26.subalgebraDef_25ˣ} {w : aux_sym_86 M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).aux_eq_lem_261

namespace AuxStruct56
variable (G : AuxStruct56 M)

def w₀ : aux_sym_86 M := G.aux_decl_218
def auxDef_6729 : aux_sym_86 M := fun i => G.aux_sym_117 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := G.aux_sym_262 fun i => (t : K) ^ c i
  inv := G.aux_sym_262 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.aux_sym_1490, ← G.aux_eq_lem_3361]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.aux_sym_1490, ← G.aux_eq_lem_3361]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem aux_eq_lem_13575 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.aux_sym_262 fun i => (t : K) ^ c i := rfl

theorem aux_lem_31800 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, aux_eq_lem_13575, aux_eq_lem_13575, aux_eq_lem_13575, ← G.aux_sym_1490]
  congr 1
  funext i
  simp [mul_zpow]

theorem aux_eq_lem_8048 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, aux_eq_lem_13575, aux_eq_lem_13575, aux_eq_lem_13575, ← G.aux_sym_1490]
  congr 1
  funext i
  simp [zpow_add₀]

theorem aux_eq_lem_15210 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := aux_sym_86.aux_eq_lem_17 fun _ => G.aux_lem_27254 _ _

theorem aux_eq_lem_10851 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.auxDef_6729 = G.auxDef_6729 := aux_sym_86.aux_eq_lem_17 fun _ => G.aux_lem_27254 _ _

variable {G} {n : M.toAuxStruct26.subalgebraDef_25ˣ}

theorem aux_eq_lem_13701 (h₀ : n • G.w₀ = G.auxDef_6729) (h₁ : n • G.auxDef_6729 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.aux_eq_lem_2596 (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.aux_iff_lem_930 (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.aux_iff_lem_930 (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem aux_eq_lem_10230 (h₀ : n • G.w₀ = G.auxDef_6729) (h₁ : n • G.auxDef_6729 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.aux_eq_lem_1357 fun b => ?_)
  simp only [Units.val_mul, aux_eq_lem_13575, mul_assoc, G.aux_eq_lem_16435, mul_smul_comm, aux_eq_lem_13701 h₀ h₁]
  rw [← mul_assoc, G.aux_eq_lem_16435, smul_mul_assoc]
  simp
end AuxStruct56

namespace AuxStruct330
variable (S : AuxStruct330 M)

def aux_sym_10153 (α : K) : M.toAuxStruct26.subalgebraDef_25ˣ := S.aux_lem_11450.aux_sym_303 α
def aux_sym_4028 (β : K) : M.toAuxStruct26.subalgebraDef_25ˣ := S.aux_decl_608.aux_sym_303 β

theorem aux_eq_lem_15602 (α β : K) : S.aux_sym_10153 (α + β) = S.aux_sym_10153 α * S.aux_sym_10153 β := S.aux_lem_11450.aux_lem_11522 α β
theorem aux_eq_lem_2531 (α β : K) : S.aux_sym_4028 (α + β) = S.aux_sym_4028 α * S.aux_sym_4028 β := S.aux_decl_608.aux_lem_11522 α β

theorem aux_eq_lem_8742 (α : K) (t : Kˣ) : S.aux_sym_10153 (α * t) = (S.toAuxStruct56.tor id t)⁻¹ * S.aux_sym_10153 α * S.toAuxStruct56.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.aux_lem_11450.aux_eq_lem_8030 (fun i l => by simp [zpow_add₀]) α)

theorem aux_eq_lem_3080 (β : K) (t : Kˣ) : S.aux_sym_4028 (β * (t : K)⁻¹) = (S.toAuxStruct56.tor id t)⁻¹ * S.aux_sym_4028 β * S.toAuxStruct56.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.aux_decl_608.aux_eq_lem_8030 (fun i l => by simp [zpow_add₀]) β)

theorem aux_lem_31039 (β : K) : S.toAuxStruct56.AuxNs882 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.aux_decl_608.aux_decl_431, S.idem]
  · rw [S.fld_998 β a b hlt, S.aux_sym_8686 a b hlt.ne]

theorem aux_eq_lem_1775 (α : K) : S.aux_sym_10153 α • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.auxDef_6729 :=
  aux_sym_86.aux_eq_lem_17 fun _ => S.toAuxStruct56.aux_iff_lem_189.2 fun a ha b hb => S.aux_sym_8579 α a b (hb.trans_le ha)

theorem aux_eq_lem_16011 (β : K) : S.aux_sym_4028 β • S.toAuxStruct56.w₀ = S.toAuxStruct56.w₀ := aux_sym_86.aux_eq_lem_17 (S.aux_lem_31039 β).aux_sym_472

theorem aux_eq_lem_3093 {s : K} (hs : s ≠ 0) : S.aux_sym_10153 s • S.toAuxStruct56.w₀ = S.aux_sym_4028 s⁻¹ • S.toAuxStruct56.auxDef_6729 := by
  have join : S.aux_sym_10153 1 • S.toAuxStruct56.w₀ = S.aux_sym_4028 1 • S.toAuxStruct56.auxDef_6729 := funext S.join
  have hu := S.aux_eq_lem_8742 1 (Units.mk0 s hs)
  have aux_sym_6589 := S.aux_eq_lem_3080 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu aux_sym_6589
  rw [hu, aux_sym_6589, mul_smul, mul_smul, mul_smul, mul_smul, AuxStruct56.aux_eq_lem_15210, AuxStruct56.aux_eq_lem_10851, join]

theorem aux_eq_lem_1269 {s : K} (hs : s ≠ 0) : S.aux_sym_4028 s • S.toAuxStruct56.auxDef_6729 = S.aux_sym_10153 s⁻¹ • S.toAuxStruct56.w₀ := by
  rw [S.aux_eq_lem_3093 (inv_ne_zero hs), inv_inv]

theorem aux_eq_lem_1190 (α β : K) (w : aux_sym_86 M) : S.aux_sym_10153 α • S.aux_sym_10153 β • w = S.aux_sym_10153 (α + β) • w := by rw [aux_eq_lem_15602, mul_smul]

theorem aux_eq_lem_10222 (α β : K) (w : aux_sym_86 M) : S.aux_sym_4028 α • S.aux_sym_4028 β • w = S.aux_sym_4028 (α + β) • w := by rw [aux_eq_lem_2531, mul_smul]

theorem aux_eq_lem_12613 (w : aux_sym_86 M) : S.aux_sym_10153 0 • w = w := by rw [aux_sym_10153, S.aux_lem_11450.aux_eq_lem_13263, one_smul]

theorem aux_eq_lem_5487 (w : aux_sym_86 M) : S.aux_sym_4028 0 • w = w := by rw [aux_sym_4028, S.aux_decl_608.aux_eq_lem_13263, one_smul]

theorem aux_eq_lem_5583 (t : K) (w : aux_sym_86 M) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • w = S.aux_sym_10153 t • S.aux_sym_4028 (-t⁻¹) • S.aux_sym_10153 t • w := by
  rw [aux_sym_4088, mul_smul, mul_smul]

theorem aux_eq_lem_13062 {t : K} (ht : t ≠ 0) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.toAuxStruct56.w₀ = S.toAuxStruct56.auxDef_6729 := by
  rw [aux_eq_lem_5583, S.aux_eq_lem_3093 ht, aux_eq_lem_10222, neg_add_cancel, aux_eq_lem_5487, aux_eq_lem_1775]

theorem aux_eq_lem_16344 {t : K} (ht : t ≠ 0) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.w₀ := by
  rw [aux_eq_lem_5583, aux_eq_lem_1775, S.aux_eq_lem_1269 (neg_ne_zero.2 (inv_ne_zero ht)), aux_eq_lem_1190, inv_neg, inv_inv,
    add_neg_cancel, aux_eq_lem_12613]

theorem aux_eq_lem_4304 {t : K} (ht : t ≠ 0) (a : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.aux_sym_10153 a • S.toAuxStruct56.w₀ = S.aux_sym_4028 (-a / t ^ 2) • S.toAuxStruct56.auxDef_6729 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [aux_eq_lem_12613, S.aux_eq_lem_13062 ht, neg_zero, zero_div, aux_eq_lem_5487]
  rw [aux_eq_lem_5583, aux_eq_lem_1190]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, aux_eq_lem_12613, aux_eq_lem_16011, S.aux_eq_lem_3093 ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.aux_eq_lem_3093 h₀, aux_eq_lem_10222, e, S.aux_eq_lem_1269 (by           simp [*]), aux_eq_lem_1190, S.aux_eq_lem_1269 (by simp [*])]
    congr 2
    field_simp
    ring

theorem aux_eq_lem_13867 (t : Kˣ) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1)⁻¹ = S.toAuxStruct56.tor (fun i => -2 * i - 1) t := by
  have conj : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t = (S.toAuxStruct56.tor id t)⁻¹ * aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1 * S.toAuxStruct56.tor id t := by
    have hu := S.aux_eq_lem_8742 1 t
    have aux_sym_6589 := S.aux_eq_lem_3080 (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at aux_sym_6589
    rw [aux_sym_4088, aux_sym_4088, hu, aux_sym_6589, inv_one]
    group
  rw [conj, mul_assoc _ (aux_sym_4088 _ _ _), AuxStruct56.aux_eq_lem_10230 (S.aux_eq_lem_13062 one_ne_zero) (S.aux_eq_lem_16344 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← AuxStruct56.aux_eq_lem_8048]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem aux_lem_9669 {n : M.toAuxStruct26.subalgebraDef_25ˣ} (h₀ : n • S.toAuxStruct56.w₀ = S.toAuxStruct56.auxDef_6729) (h₁ : n • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.w₀)
    (a : K) : S.toAuxStruct56.AuxNs882 (n * S.aux_sym_10153 a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [AuxStruct56.aux_eq_lem_13701 h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have aux_sym_7739 : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.aux_lem_11450.aux_decl_431, S.idem]
    · rw [S.aux_sym_8579 a _ _ (by omega), S.aux_sym_8686 _ _ (by omega)]
  calc S.π i * (n * S.aux_sym_10153 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [aux_sym_7739, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem aux_eq_lem_16062 {t : K} (ht : t ≠ 0) (a : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * S.aux_sym_10153 a = S.aux_sym_4028 (-a / t ^ 2) * aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t := by
  set n := aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t
  have h₀ : n • S.toAuxStruct56.w₀ = S.toAuxStruct56.auxDef_6729 := S.aux_eq_lem_13062 ht
  have fix : ((S.aux_sym_4028 (-a / t ^ 2))⁻¹ * (n * S.aux_sym_10153 a * n⁻¹)) • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.auxDef_6729 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.aux_eq_lem_4304 ht, inv_smul_smul]
  have one : (S.aux_sym_4028 (-a / t ^ 2))⁻¹ * (n * S.aux_sym_10153 a * n⁻¹) = 1 := by
    refine Units.ext (AuxStruct56.AuxNs882.aux_eq_lem_43 ((S.aux_lem_31039 _).mul (S.aux_lem_9669 h₀ (S.aux_eq_lem_16344 ht) a)) fun i => ?_)
    simpa only [Stab, aux_sym_86.aux_eq_lem_2, AuxStruct56.auxDef_6729, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem aux_eq_lem_8623 {t : K} (ht : t ≠ 0) (b : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * S.aux_sym_4028 b = S.aux_sym_10153 (-(t ^ 2 * b)) * aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t := by
  have inv : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 (-t) = (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t)⁻¹ := by
    simp only [aux_sym_4088, aux_sym_10153, aux_sym_4028, inv_neg, AuxNs3771.aux_eq_lem_7670]
    group
  have h := S.aux_eq_lem_16062 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem aux_lem_93 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toAuxStruct26.subalgebraDef_25ˣ, (∀ α, ρ (auxDef_1167 α) = S.aux_sym_10153 α) ∧
    (∀ β, ρ (auxDef_6312 β) = S.aux_sym_4028 β) ∧ ∀ t : Kˣ, ρ (auxDef_11672 t) = S.toAuxStruct56.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, aux_sym_6589⟩ := aux_eq_lem_11601 S.aux_sym_10153 S.aux_sym_4028 S.aux_eq_lem_15602 S.aux_eq_lem_2531 (fun _ => S.aux_eq_lem_16062) (fun _ => S.aux_eq_lem_8623)
    fun s hs t ht => by
      have h := S.toAuxStruct56.aux_lem_31800 (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.aux_eq_lem_13867, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, aux_sym_6589, fun t => ?_⟩
  rw [← S.aux_eq_lem_13867, ← aux_sym_1256.aux_eq_lem_13867]
  simp only [aux_sym_4088, map_mul, map_inv, hu, aux_sym_6589]
end AuxStruct330
end aux_sym_4249.aux_sym_1256
