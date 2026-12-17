import Proofs.MvPolynomial.MvpolyMatrixLinearMap26
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxLemmas1497

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_2591 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_2832 (co aux_sym_9323 aux_sym_3063)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_8093)
open aux_sym_4729.B (aux_sym_3383)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)

variable {b b' : ℕ} (l : b ≤ b')
include l
theorem AuxNs2949.mono {g r M a : ℕ} (h : AuxNs2949 g r M a b) : AuxNs2949 g r M a b' :=
  ⟨h.law, h.low, fun T m => (h.aux_sym_6938 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩, fun T m => (h.aux_sym_554 T m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
theorem aux_sym_4509.mono {D κ} [Fintype κ] {t : _ → κ → ℂ} {Λ a j 𝒥} (h : aux_sym_4509 D t Λ a j b 𝒥) : aux_sym_4509 D t Λ a j b' 𝒥 :=
  ⟨h.aux_sym_5811, h.law, h.low, fun y m => (h.aux_sym_554 y m).imp fun _ p => ⟨p.1.trans l, p.2⟩⟩
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
theorem aux_sym_4890.mono {e : AuxNs79 D μ₀ r B 𝔲} (h : aux_sym_4890 e b) : aux_sym_4890 e b' := ⟨h.1.trans l, h.2.1.trans l, fun _ _ _ => aux_sym_4729.B.aux_lem_31587 (h.2.2.1 _ _ _) l,
  fun t m A p q i => (h.2.2.2 t m A p q i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) p)⟩
theorem aux_subset_lem_197 {Γ} : complexFinsetSumDef_3 D μ₀ Γ b ⊆ complexFinsetSumDef_3 D μ₀ Γ b' := fun _ ⟨k, p, s, f, h, q⟩ =>
  ⟨k, p.trans l, s, f, fun c m => ⟨fun i => aux_sym_4729.B.aux_lem_31587 ((h c m).1 i) l, (h c m).2⟩, q⟩
omit l
theorem aux_sym_4970 {F k R} (g : aux_sym_4729.AuxStruct114 F) (b : aux_sym_6058 R) (l : k ≤ 999) : E k R ≤ F R := aux_le_lem_461 (m := 0) g b le_rfl l
theorem aux_lem_31238 (aux_sym_8407 : aux_sym_2832.aux_sym_10729) (aux_sym_2765 : aux_sym_2832.auxDef_5463) : auxDef_2837 := by
  rintro fs sc sr up F aux_sym_10862 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal aux_sym_2908 Γ lb δ _ ⟨𝒢, hG, rfl⟩
  have h_step_33566 : aux_sym_6058 (R + M) := aux_sym_2908.aux_decl_868.mono le_add_self
  obtain ⟨a, p, fs⟩ := fs g M r (E 95 (R + M)) (aux_sym_2908.mono le_rfl le_self_add) ⟨aux_sym_3620.aux_le_lem_7464 95 le_add_self, aux_sym_8093 95 (aux_sym_3644.2.1.trans le_self_add)⟩
  obtain ⟨a', p', j, pj, 𝒥, sc, ms⟩ := sc n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal aux_sym_2908
  rw [aux_sym_3620.aux_eq_lem_9873] at p fs
  replace up := up n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ a a' j _ 𝒥 (h_step_33566.E _) p (aux_sym_3620.up p') (aux_sym_3620.up pj)
    ((sr n D μ₀ h₀ g r B 𝔲 e R aux_sym_3644).mono (aux_sym_3620.up (aux_sym_3620.aux_le_lem_7464 3 le_self_add))) fs (sc.mono (aux_sym_3620.up le_rfl))
    (fun γ h => ⟨lb.1.1 γ h, let ⟨β, y, δ, δ', z, w, v⟩ := lb.2 γ h; ⟨β, y, δ, ⟨δ', z, w⟩, v⟩⟩) δ
  obtain ⟨π₁, π₂, π, -⟩ := (aux_sym_8407 g' 0).2 g r M
  have aux_sym_4537 : ∀ μ ∈ aux_sym_94 D μ₀, (show aux_sym_9078.aux_sym_3628 (g' + 0) from τ (e.σ μ).2) ∈ aux_sym_2832.aux_sym_10858 g' 0 := fun μ m =>
    ⟨(ms _ (aux_sym_283 e m).2.1).1, ms _ (aux_sym_283 e m).2.1⟩
  have ev : ∀ μ ∈ aux_sym_94 D μ₀, ∀ P, eval (aux_sym_2838 (co M) (fun y => aux_sym_9078.aux_sym_9136 M (τ y)) (e.σ μ)) (rename (fun k => (π₁ k, (π₂ k).2)) P) =
      eval (co M (aux_sym_178 e τ μ)) P := fun μ m P => by
    rw [eval_rename]
    have : ∀ k : aux_sym_3063 g' 0 M, co M (show aux_sym_9078.aux_sym_3628 (g' + 0) from τ (e.σ μ).2) k = aux_sym_9078.aux_sym_9136 M (τ (e.σ μ).2) k.2 := by
      rintro ⟨_ | o, c⟩
      exacts [(((aux_sym_8407 g' 0).1 _ (aux_sym_4537 μ m)).2.2.2 M (none, c)).2, o.1.1.elim0]
    exact congrArg (eval · P) (funext fun k => ((π _ (aux_sym_283 e m).1 _ (aux_sym_4537 μ m) k).trans (congrArg (_ * ·) (this _))).symm)
  have le : E 2 (δ + E (1 + 95) (R + M)) ≤ F (δ + R + M) := by
    have aux_sym_2926 := h_step_33566.mono (show _ ≤ δ + R + M by omega)
    exact (aux_sym_3620.aux_le_lem_7464 2 (aux_sym_302 (k := 1 + 95) aux_sym_2926 (.add (.aux_decl_256 (aux_sym_8093 _ (by omega))) (.aux_decl_256 (aux_sym_3620.aux_le_lem_7464 _ (by omega)))))).trans
      ((aux_sym_3620.aux_eq_lem_9873 _ _ _).trans_le (aux_sym_4970 aux_sym_10862 aux_sym_2926 (by norm_num)))
  refine aux_lem_14664 (D := D.aux_decl_417) (fun _ => And.left) fun μ m z => ?_
  obtain ⟨P, hP, z⟩ : ∃ P ∈ 𝒢, eval (co M (aux_sym_178 e τ μ)) P ≠ 0 := by
    by_contra! y
    exact z ⟨m, ((aux_sym_2765 g r g' 0).1 _ _).1.2 ⟨(aux_sym_283 e m).1, aux_sym_4537 μ m⟩, y⟩
  obtain ⟨T, u, v⟩ := up (rename _ P) ⟨(hG P hP).1.imp fun _ y => ⟨y.1, y.2.rename_isHomogeneous⟩, fun _ => trivial⟩
  obtain ⟨f, y, w⟩ : ∃ f ∈ T, f μ ≠ 0 := by
    by_contra! y
    exact z ((ev μ m P).symm.trans (v.ge ⟨m, y⟩).2)
  exact ⟨f, aux_subset_lem_197 le (u y), w, fun ν k => (v.le ⟨k.1, (ev ν k.1 P).trans (k.2.2 P hP)⟩).2 f y⟩
end AuxNs5875.AuxNs399
