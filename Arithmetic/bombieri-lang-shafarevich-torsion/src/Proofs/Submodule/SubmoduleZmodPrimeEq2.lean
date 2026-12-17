import Proofs.Topology.ZmodEventuallyFilter2
import Proofs.Topology.PrimeFilterNnrealEq
import Proofs.Finset.FinsetExists2
import Proofs.Submodule.SubmoduleNnrealFinsetEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2709
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem aux_lem_17748 (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) = S.G (aux_sym_9676 U) (m + 1) i (aux_sym_1256.aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

theorem eventually_filter_exists_lem_6 (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : aux_sym_7019 p o}
    (ha : a 0 = 1) (N' : AuxNs5727 W.M) (hu : N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)))
    (hd : N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.aux_sym_122 p D c (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.aux_eq_lem_5389 hU hI ok o ι
  have hN : N' = (X.aux_sym_1545 0).map hφ := AuxNs5727.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aux_eq_lem_13061]; rfl)
    (by rw [hd, ← e _ (.inr (aux_lem_33376 _ _)), ← X.aux_eq_lem_3632]; rfl)
  obtain ⟨c, hc⟩ := X.finsupp_lem_46 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (AuxNs5727.aux_sym_122.aux_iff_lem_23 hφ).2 (hD ())

end AuxNs2709

open AuxNs2709 in
theorem aux_lem_16982 : AuxNs2709 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N' _ h_step_23599 _ h_step_24539 h_step_29155
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({aux_sym_6593 p o ι 1, aux_sym_6593 p m ι 1} : Finset _)
  have h_step_42896 : aux_sym_1256.AuxNs2909 fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω) := by
    have := (aux_lem_19671 (ι := ι) (l := 1) (m := m)).comp
      (aux_sym_1256.aux_lem_30302 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [aux_sym_1256.zmod_eq_lem_170 hle]
    exact this
  obtain ⟨g, hg, h_step_13826⟩ := aux_sym_1256.conj (Z := aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o))
    (Z' := fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)) (I := I)
    (of_finset_lem_47 (by simp [I]))
    (fun _ _ h => congrArg (aux_sym_1256.aux_sym_27 p (o + 1)) (of_finset_lem_47 (by simp [I]) h))
    (aux_sym_1256.aux_sym_1069.aux_lem_22646 aux_lem_19671 h_step_42896)
  have hd : Disjoint {aux_sym_6593 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_step_53760 : aux_sym_1256.aux_decl_574 g (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) = aux_sym_4243 ι (aux_sym_253 0) :=
    AuxNs36.AuxNs4101.eq_of_finset_lem_227 hg hd (of_finset_lem_47 (Finset.mem_singleton_self _))
  set a : aux_sym_7019 p o := aux_sym_253 0 + (p : ZMod (p ^ (o + 1))) ^ c • aux_sym_253 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)) = g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 a) := by
    rw [show aux_sym_251 a = aux_decl_292 a (o + 1) from (aux_eq_lem_2083 a).symm, aux_lem_17748 S ok ι g (aux_lem_21015 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_step_53760 ω
    have e1 := congrFun h_step_13826 ω
    have aux_sym_3994 := congrFun h_step_23599 ω
    simp only [aux_sym_1256.aux_decl_574, Function.comp_apply] at e0 e1 aux_sym_3994 ⊢
    simp only [a, aux_sym_4243, aux_sym_1256.aux_lem_32335, aux_sym_1256.aux_eq_lem_4425] at e0 e1 ⊢
    have hp : aux_sym_1256.aux_sym_27 p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [aux_sym_1256.zmod_eq_lem_170 hle, map_pow, map_natCast]
    rw [aux_sym_1256.aux_sym_3771 hle, aux_sym_1256.aux_sym_6601 hle, aux_sym_3994, e0, e1, hp]
  have up := (AuxNs36.aux_lem_31062 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have aux_sym_9054 := (aux_sym_948 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.fld_1840 g) = N' := AuxNs5727.ext (by show g • N'.up = N'.up; rw [h_step_24539]; exact up)
    (by show g • N'.aux_sym_9054 = N'.aux_sym_9054; rw [h_step_29155]; exact aux_sym_9054)
  obtain ⟨c', hc'⟩ := eventually_filter_exists_lem_6 S hU hI ok ι ha N' h_step_24539 h_step_29155
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (AuxNs5727.aux_sym_122.aux_iff_lem_23 (W.fld_1840 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end aux_sym_5167.aux_sym_10058.AuxNs4129
