module
public import Proofs.Polynomial.PolyFinsetCoeffEqZero3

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
  funext fun i => Stab.aux_eq_lem_261 (h i)

namespace AuxStruct56
variable (G : AuxStruct56 M)

def w₀ : aux_sym_86 M := G.aux_decl_218
def auxDef_6729 : aux_sym_86 M := fun i => G.aux_sym_117 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toAuxStruct26.subalgebraDef_25ˣ where
  val := G.aux_sym_262 fun i => (t : K) ^ c i
  inv := G.aux_sym_262 fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.aux_sym_1490, ← G.aux_eq_lem_3361]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.aux_sym_1490, ← G.aux_eq_lem_3361]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem aux_eq_lem_13575 (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.aux_sym_262 fun i => (t : K) ^ c i := rfl

theorem aux_lem_31800 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [aux_eq_lem_13575, ← aux_sym_1490, mul_zpow, Pi.mul_def]

theorem aux_eq_lem_8048 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [aux_eq_lem_13575, ← aux_sym_1490, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem aux_eq_lem_15210 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  aux_sym_86.aux_eq_lem_17 fun i => by
    show Stab (G.aux_sym_262 _) (G.aux_decl_218 i)
    rw [G.aux_eq_lem_4787]
    exact G.aux_lem_27254 _ _

theorem aux_eq_lem_10851 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.auxDef_6729 = G.auxDef_6729 :=
  aux_sym_86.aux_eq_lem_17 fun i => by
    show Stab (G.aux_sym_262 _) (G.aux_sym_117 (-i))
    rw [G.aux_eq_lem_1936]
    exact G.aux_lem_27254 _ _

variable {G} {n : M.toAuxStruct26.subalgebraDef_25ˣ}

theorem aux_eq_lem_13701 (h₀ : n • G.w₀ = G.auxDef_6729) (h₁ : n • G.auxDef_6729 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.aux_eq_lem_2596 (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.aux_decl_164 (Set.Ici c)).linearMapDef_4 n.1 ≤ G.aux_decl_164 (Set.Iio (-c)) := by
    rw [← G.aux_eq_lem_4787, ← G.aux_eq_lem_1936]; exact (congrFun h₀ c).le
  have e₁ : (G.aux_decl_164 (Set.Iio (c + 1))).linearMapDef_4 n.1 ≤ G.aux_decl_164 (Set.Ici (-c - 1)) := by
    rw [← G.aux_eq_lem_4787, ← G.aux_eq_lem_1936, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.aux_iff_lem_930.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.aux_iff_lem_930.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem aux_eq_lem_10230 (h₀ : n • G.w₀ = G.auxDef_6729) (h₁ : n • G.auxDef_6729 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.aux_eq_lem_1357 fun j => ?_)
  simp only [Units.val_mul, aux_eq_lem_13575, mul_assoc, aux_eq_lem_16435, mul_smul_comm, aux_eq_lem_13701 h₀ h₁]
  rw [← mul_assoc, aux_eq_lem_16435, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end AuxStruct56

namespace AuxStruct330
variable (S : AuxStruct330 M)

def aux_sym_10153 (α : K) : M.toAuxStruct26.subalgebraDef_25ˣ := S.aux_lem_11450.aux_sym_303 α
def aux_sym_4028 (β : K) : M.toAuxStruct26.subalgebraDef_25ˣ := S.aux_decl_608.aux_sym_303 β

theorem aux_eq_lem_15602 (α β : K) : S.aux_sym_10153 (α + β) = S.aux_sym_10153 α * S.aux_sym_10153 β := S.aux_lem_11450.aux_lem_11522 α β
theorem aux_eq_lem_2531 (α β : K) : S.aux_sym_4028 (α + β) = S.aux_sym_4028 α * S.aux_sym_4028 β := S.aux_decl_608.aux_lem_11522 α β

theorem aux_eq_lem_8742 (α : K) (t : Kˣ) : S.aux_sym_10153 (α * t) = (S.toAuxStruct56.tor id t)⁻¹ * S.aux_sym_10153 α * S.toAuxStruct56.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.aux_lem_11450.aux_eq_lem_8030 (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem aux_eq_lem_3080 (β : K) (t : Kˣ) : S.aux_sym_4028 (β * (t : K)⁻¹) = (S.toAuxStruct56.tor id t)⁻¹ * S.aux_sym_4028 β * S.toAuxStruct56.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.aux_decl_608.aux_eq_lem_8030 (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem aux_lem_31039 (β : K) : S.toAuxStruct56.AuxNs882 (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.fld_998 β a b h, S.aux_sym_8686 a b h.ne]
  · rw [S.aux_decl_608.aux_decl_431, S.idem]

theorem aux_eq_lem_1775 (α : K) : S.aux_sym_10153 α • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.auxDef_6729 :=
  aux_sym_86.aux_eq_lem_17 fun i => by
    show (S.toAuxStruct56.aux_sym_117 (-i)).linearMapDef_4 (S.u α) ≤ S.toAuxStruct56.aux_sym_117 (-i)
    rw [S.toAuxStruct56.aux_eq_lem_1936, S.toAuxStruct56.aux_iff_lem_930]
    exact fun a ha b hb => S.aux_sym_8579 α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem aux_eq_lem_16011 (β : K) : S.aux_sym_4028 β • S.toAuxStruct56.w₀ = S.toAuxStruct56.w₀ :=
  aux_sym_86.aux_eq_lem_17 fun i => by
    show (S.toAuxStruct56.aux_decl_218 i).linearMapDef_4 (S.v β) ≤ S.toAuxStruct56.aux_decl_218 i
    rw [S.toAuxStruct56.aux_eq_lem_4787, S.toAuxStruct56.aux_iff_lem_930]
    exact fun a ha b hb => S.fld_998 β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem aux_eq_lem_3093 {s : K} (hs : s ≠ 0) : S.aux_sym_10153 s • S.toAuxStruct56.w₀ = S.aux_sym_4028 s⁻¹ • S.toAuxStruct56.auxDef_6729 := by
  have hu := S.aux_eq_lem_8742 1 (Units.mk0 s hs)
  have aux_sym_6589 := S.aux_eq_lem_3080 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu aux_sym_6589
  simp only [hu, aux_sym_6589, mul_smul, AuxStruct56.aux_eq_lem_15210, AuxStruct56.aux_eq_lem_10851]
  rw [show S.aux_sym_10153 1 • S.toAuxStruct56.w₀ = S.aux_sym_4028 1 • S.toAuxStruct56.auxDef_6729 from funext S.join]

theorem aux_eq_lem_1269 {s : K} (hs : s ≠ 0) : S.aux_sym_4028 s • S.toAuxStruct56.auxDef_6729 = S.aux_sym_10153 s⁻¹ • S.toAuxStruct56.w₀ := by
  rw [S.aux_eq_lem_3093 (inv_ne_zero hs), inv_inv]

theorem aux_eq_lem_1190 (α β : K) (w : aux_sym_86 M) : S.aux_sym_10153 α • S.aux_sym_10153 β • w = S.aux_sym_10153 (α + β) • w := by
  rw [← mul_smul, ← S.aux_eq_lem_15602]

theorem aux_eq_lem_10222 (α β : K) (w : aux_sym_86 M) : S.aux_sym_4028 α • S.aux_sym_4028 β • w = S.aux_sym_4028 (α + β) • w := by
  rw [← mul_smul, ← S.aux_eq_lem_2531]

theorem aux_eq_lem_12613 (w : aux_sym_86 M) : S.aux_sym_10153 0 • w = w := by
  rw [show S.aux_sym_10153 0 = 1 from S.aux_lem_11450.aux_eq_lem_13263, one_smul]

theorem aux_eq_lem_5487 (w : aux_sym_86 M) : S.aux_sym_4028 0 • w = w := by
  rw [show S.aux_sym_4028 0 = 1 from S.aux_decl_608.aux_eq_lem_13263, one_smul]

theorem aux_eq_lem_5583 (t : K) (w : aux_sym_86 M) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • w = S.aux_sym_10153 t • S.aux_sym_4028 (-t⁻¹) • S.aux_sym_10153 t • w := by
  rw [aux_sym_4088, mul_smul, mul_smul]

theorem aux_eq_lem_13062 {t : K} (ht : t ≠ 0) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.toAuxStruct56.w₀ = S.toAuxStruct56.auxDef_6729 := by
  rw [S.aux_eq_lem_5583, S.aux_eq_lem_3093 ht, S.aux_eq_lem_10222, neg_add_cancel, S.aux_eq_lem_5487, S.aux_eq_lem_1775]

theorem aux_eq_lem_16344 {t : K} (ht : t ≠ 0) : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.w₀ := by
  rw [S.aux_eq_lem_5583, S.aux_eq_lem_1775, S.aux_eq_lem_1269 (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.aux_eq_lem_1190, add_neg_cancel, S.aux_eq_lem_12613]

theorem aux_eq_lem_4304 {t : K} (ht : t ≠ 0) (a : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t • S.aux_sym_10153 a • S.toAuxStruct56.w₀ = S.aux_sym_4028 (-a / t ^ 2) • S.toAuxStruct56.auxDef_6729 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.aux_eq_lem_12613, S.aux_eq_lem_13062 ht, neg_zero, zero_div, S.aux_eq_lem_5487]
  rw [S.aux_eq_lem_5583, S.aux_eq_lem_1190]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.aux_eq_lem_12613, S.aux_eq_lem_16011, S.aux_eq_lem_3093 ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.aux_eq_lem_3093 h, S.aux_eq_lem_10222, hc, S.aux_eq_lem_1269 (by simp [*]), S.aux_eq_lem_1190, hx,
    S.aux_eq_lem_3093 (by simp [*]), inv_inv]

theorem aux_eq_lem_13867 (t : Kˣ) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1)⁻¹ = S.toAuxStruct56.tor (fun i => -2 * i - 1) t := by
  have hu := S.aux_eq_lem_8742 1 t
  have aux_sym_6589 := S.aux_eq_lem_3080 (-1) t
  simp only [one_mul, neg_one_mul] at hu aux_sym_6589
  have hs := AuxStruct56.aux_eq_lem_10230 (S.aux_eq_lem_13062 one_ne_zero) (S.aux_eq_lem_16344 one_ne_zero) id t
  calc _ = (S.toAuxStruct56.tor id t)⁻¹ * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1 * S.toAuxStruct56.tor id t) * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1)⁻¹ := by
        simp only [aux_sym_4088, inv_one, hu, aux_sym_6589]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← AuxStruct56.aux_eq_lem_8048]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem aux_lem_9669 {n : M.toAuxStruct26.subalgebraDef_25ˣ} (h₀ : n • S.toAuxStruct56.w₀ = S.toAuxStruct56.auxDef_6729) (h₁ : n • S.toAuxStruct56.auxDef_6729 = S.toAuxStruct56.w₀)
    (a : K) : S.toAuxStruct56.AuxNs882 (n * S.aux_sym_10153 a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [AuxStruct56.aux_eq_lem_13701 h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := AuxStruct56.aux_eq_lem_13701 (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.aux_sym_10153 a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.aux_sym_8579 a _ _ (by omega), mul_zero, zero_mul, S.aux_sym_8686 i j h.ne]
  · rw [e, S.aux_lem_11450.aux_decl_431, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem aux_eq_lem_16062 {t : K} (ht : t ≠ 0) (a : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * S.aux_sym_10153 a = S.aux_sym_4028 (-a / t ^ 2) * aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t := by
  have h₀ := S.aux_eq_lem_13062 ht
  have fix : ((S.aux_sym_4028 (-a / t ^ 2))⁻¹ * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * S.aux_sym_10153 a * (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t)⁻¹)) • S.toAuxStruct56.auxDef_6729 =
      S.toAuxStruct56.auxDef_6729 := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.aux_eq_lem_4304 ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| AuxStruct56.AuxNs882.aux_eq_lem_43 ((S.aux_lem_31039 (-(-a / t ^ 2))).mul (S.aux_lem_9669 h₀ (S.aux_eq_lem_16344 ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toAuxStruct56.aux_sym_117 (-(-k))).linearMapDef_4 _ = S.toAuxStruct56.aux_sym_117 (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem aux_eq_lem_8623 {t : K} (ht : t ≠ 0) (b : K) :
    aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t * S.aux_sym_4028 b = S.aux_sym_10153 (-(t ^ 2 * b)) * aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t := by
  have hn : aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 (-t) = (aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 t)⁻¹ := by
    simp only [aux_sym_4088, aux_sym_10153, aux_sym_4028, inv_neg, neg_neg, S.aux_lem_11450.aux_eq_lem_7670, S.aux_decl_608.aux_eq_lem_7670]
    group
  have h := S.aux_eq_lem_16062 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem aux_lem_93 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toAuxStruct26.subalgebraDef_25ˣ, (∀ α, ρ (auxDef_1167 α) = S.aux_sym_10153 α) ∧
    (∀ β, ρ (auxDef_6312 β) = S.aux_sym_4028 β) ∧ ∀ t : Kˣ, ρ (auxDef_11672 t) = S.toAuxStruct56.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.aux_eq_lem_13867 (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := aux_eq_lem_11601 S.aux_sym_10153 S.aux_sym_4028 S.aux_eq_lem_15602 S.aux_eq_lem_2531 (fun t ht a => S.aux_eq_lem_16062 ht a)
    (fun t ht b => S.aux_eq_lem_8623 ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← AuxStruct56.aux_lem_31800]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.aux_eq_lem_13867 t, ← _root_.aux_sym_4249.aux_sym_1256.aux_eq_lem_13867 t, map_mul, map_inv]
  simp only [aux_sym_4088, map_mul, hl, hu]
end AuxStruct330
end aux_sym_4249.aux_sym_1256
