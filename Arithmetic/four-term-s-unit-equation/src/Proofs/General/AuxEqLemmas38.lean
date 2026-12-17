import Proofs.Norm.AlgHomNorm2

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

namespace AuxStruct114
variable {κ : Type} [Field κ] {G : AuxStruct114 κ}

theorem aux_sym_3779 {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (h_step_37178 : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ aux_sym_5702 ∈ G.C, u = aux_sym_5702 ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = aux_sym_5702 ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low ht (g := (s + s' * t) ^ 4) (by hh) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low ht (g := (s ^ 2 + s) ^ 4) (by hh) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := aux_lem_114 (aux_sym_1867 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by hh)
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two)
  have aux_sym_7858 : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := aux_sym_256 ht (aux_sym_1867 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by hh)
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two) (by norm_num)
  have h_step_53755 : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by c2 two, aux_sym_7858
  have aux_sym_755 := aux_sym_256 ht (aux_sym_1867 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by hh)
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by hh)
    (by c2 two, t ^ 6 * h_step_53755 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_step_37178) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, h_step_53755, ?_⟩
  c2 two, t ^ 4 * aux_sym_755 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * h_step_37178
end AuxStruct114

end aux_sym_5167.AuxNs1900
